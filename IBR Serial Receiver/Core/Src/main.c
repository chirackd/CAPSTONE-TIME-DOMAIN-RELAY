/* USER CODE BEGIN Header */
/**
  ******************************************************************************
  * @file    main.c
  * @brief   Relay A + Relay B live UART acquisition and test diagnostics
  *
  *          STM32G474RE / LPUART1 / one STM32 for both line terminals.
  *          HIGH-RATE DMA MONITOR BUILD: no protection trip decision is executed.
  *
  * Protocol (PC -> STM32):
  *   0xAA, 0x55, twelve little-endian IEEE-754 float32 values (48 bytes)
  *   A: Va,Vb,Vc,Ia,Ib,Ic ; B: Va,Vb,Vc,Ia,Ib,Ic
  *   Total = 50 bytes per frame at 1200 frames/s; UART 921600 8N1.
  *   DMA1 Channel1 (circular receive) + 80 MHz SYSCLK.
  *   Assumes DMA1 Channel1 is free and LPUART1 uses its ST-LINK VCP pins.
  *   Validate CubeMX configuration and ST-LINK VCP capability before testing.
  *
  * Status (STM32 -> PC): 0xAF = not ready, 0xA0 = measurements ready.
  *   0xA1 (trip) is intentionally NEVER transmitted in this test build.
  *
  * This is an educational/test demonstration, NOT a production relay.
  ******************************************************************************
  */
/* USER CODE END Header */

/* Includes ------------------------------------------------------------------*/
#include "main.h"

/* Private includes ----------------------------------------------------------*/
/* USER CODE BEGIN Includes */
#include <math.h>
#include <string.h>
/* USER CODE END Includes */

/* Private typedef -----------------------------------------------------------*/
/* USER CODE BEGIN PTD */
/* USER CODE END PTD */

/* Private define ------------------------------------------------------------*/
/* USER CODE BEGIN PD */
#define NUM_TERMINALS              2U
#define PHASES_PER_TERMINAL        3U
#define NUM_CHANNELS              12U
#define UART_PAYLOAD_BYTES        (NUM_CHANNELS * 4U)
#define CYCLE_SAMPLES             20U      /* 1200 samples/s / 60 Hz: one fundamental cycle */
#define BASELINE_START_FRAME      300U     /* 0.25 simulated seconds at 1200 samples/s */
#define BASELINE_CYCLES           2U       /* after startup, acquire two cycles */
#define LINK_GAP_MS               500U     /* temporary watchdog; not a protection communications standard */
#define STATUS_HEARTBEAT_MS       50U
#define RATE_UPDATE_MS            250U
#define UART_TEST_BAUD            921600U
#define DMA_RX_BUFFER_BYTES       1024U    /* circular byte buffer; must be power of two */
#define STATUS_NORMAL            0xA0U
#define STATUS_TRIP              0xA1U     /* reserved, not used here */
#define STATUS_NOT_READY         0xAFU
#define SAG_THRESHOLD_FRAC       0.15f    /* test marker only */
#define CURRENT_CHANGE_FRAC      0.30f    /* test marker only */
#define MIN_BASELINE_CURRENT_A   0.10f
/* USER CODE END PD */

/* Private macro -------------------------------------------------------------*/
/* USER CODE BEGIN PM */
/* USER CODE END PM */

/* Private variables ---------------------------------------------------------*/
UART_HandleTypeDef hlpuart1;
DMA_HandleTypeDef hdma_lpuart1_rx;

/* USER CODE BEGIN PV */
/* Raw samples. Inspect these 12 globals in STM32CubeIDE Expressions. */
volatile float Va_A=0.0f, Vb_A=0.0f, Vc_A=0.0f;
volatile float Ia_A=0.0f, Ib_A=0.0f, Ic_A=0.0f;
volatile float Va_B=0.0f, Vb_B=0.0f, Vc_B=0.0f;
volatile float Ia_B=0.0f, Ib_B=0.0f, Ic_B=0.0f;

/* One 20-sample, fundamental-cycle RMS measurement per terminal and phase. */
volatile float voltageRMS_A[3]={0.0f}, currentRMS_A[3]={0.0f};
volatile float voltageRMS_B[3]={0.0f}, currentRMS_B[3]={0.0f};
volatile float baselineVoltageRMS_A[3]={0.0f}, baselineCurrentRMS_A[3]={0.0f};
volatile float baselineVoltageRMS_B[3]={0.0f}, baselineCurrentRMS_B[3]={0.0f};

/* Diagnostic counters exposed to STM32CubeIDE Live Expressions.
 * Preserve counters for side-by-side comparison with the 300 Hz test. */
volatile uint32_t historyFill=0U;
volatile uint32_t samplesToNextRMS=0U;
volatile uint32_t linkGapResets=0U;
volatile uint32_t largestLinkGapMs=0U;
volatile uint32_t lastCompletedRMSFrame=0U;

/* Communication and test counters. */
volatile uint32_t receivedFrames=0U;    /* valid decoded 12-channel frames */
volatile uint32_t invalidFrames=0U;     /* invalid float payload */
volatile uint32_t uartErrors=0U;        /* HAL errors, excluding idle timeouts */
volatile uint32_t rxTimeouts=0U;       /* legacy; polling timeouts not used in DMA build */
volatile uint32_t syncTimeouts=0U;     /* legacy; polling timeouts not used in DMA build */
volatile uint32_t dmaBytesProcessed=0U;
volatile uint32_t dmaRestartCount=0U;
volatile uint32_t dmaRestartErrors=0U;
volatile uint32_t maxDmaBacklogBytes=0U;
volatile uint32_t txErrors=0U;
volatile uint32_t statusTxCount=0U;
volatile uint32_t completedCycles=0U;
volatile uint32_t frameRateHz=0U;      /* received frames / wall-clock second (updated 4 Hz) */
volatile uint32_t lastFrameIntervalUs=0U;
volatile uint32_t minFrameIntervalUs=0U;
volatile uint32_t maxFrameIntervalUs=0U;
volatile uint32_t timerClockHz=0U;
volatile uint32_t lastGoodFrameMs=0U;
volatile uint8_t streamReady=0U;
volatile uint8_t baselineReady=0U;
volatile uint8_t linkOK=0U;
volatile uint8_t lastStatusSent=0U;
volatile uint8_t tripActive=0U;        /* intentionally stays 0 in this build */

/* These are indicators for checking the fault experiment, NOT relay trips. */
volatile uint8_t faultObservedA=0U, faultObservedB=0U;
volatile uint8_t faultEverSeenA=0U, faultEverSeenB=0U;
volatile uint32_t faultEventCountA=0U, faultEventCountB=0U;
volatile uint32_t firstFaultFrameA=0U, firstFaultFrameB=0U;

static uint8_t dmaRxBuffer[DMA_RX_BUFFER_BYTES];
static uint16_t dmaReadPos=0U;
static uint8_t parserState=0U;
static uint32_t payloadCount=0U;
static uint8_t rxPayload[UART_PAYLOAD_BYTES];
static volatile uint8_t dmaErrorPending=0U;
static float cycleBuffer[CYCLE_SAMPLES][NUM_CHANNELS]={{0.0f}};
static uint32_t ringIndex=0U, ringFill=0U, samplesUntilRMS=0U;
static uint32_t baselineAccumCycles=0U;
static uint32_t lastStatusMs=0U, lastRateMs=0U, lastRateFrameCount=0U;
static uint32_t lastFrameDWT=0U;
static uint8_t haveLastFrameDWT=0U;
/* USER CODE END PV */

/* Private function prototypes -----------------------------------------------*/
void SystemClock_Config(void);
static void MX_GPIO_Init(void);
static void MX_LPUART1_UART_Init(void);

/* USER CODE BEGIN PFP */
static void sendStatus(void);
static void serviceLinkMonitor(void);
static void processMonitorFrame(const float x[NUM_CHANNELS]);
static void Enable_DMA_Clocks(void);
static void feedRxByte(uint8_t b);
static void pollDMA(void);
static void startDMAReceive(void);
/* USER CODE END PFP */

/* Private user code ---------------------------------------------------------*/
/* USER CODE BEGIN 0 */

static void updateRawMeasurements(const float x[NUM_CHANNELS])
{
    Va_A=x[0];  Vb_A=x[1];  Vc_A=x[2];
    Ia_A=x[3];  Ib_A=x[4];  Ic_A=x[5];
    Va_B=x[6];  Vb_B=x[7];  Vc_B=x[8];
    Ia_B=x[9];  Ib_B=x[10]; Ic_B=x[11];
}

static uint8_t validMeasurements(const float x[NUM_CHANNELS])
{
    /* Very broad laboratory-model sanity check; NOT a checksum or CRC. */
    for (uint32_t ch=0U; ch<NUM_CHANNELS; ++ch) {
        if (!isfinite(x[ch]) || fabsf(x[ch]) > 1000.0f) return 0U;
    }
    return 1U;
}

static void updateFrameTiming(void)
{
    /* DWT measures *arrival* interval at the STM32, not solver step time. */
    uint32_t now=DWT->CYCCNT;
    if (haveLastFrameDWT && timerClockHz!=0U) {
        uint32_t delta=(uint32_t)(now-lastFrameDWT); /* wrap safe */
        uint32_t dt=(uint32_t)(((uint64_t)delta*1000000ULL)/timerClockHz);
        lastFrameIntervalUs=dt;
        if (minFrameIntervalUs==0U || dt<minFrameIntervalUs) minFrameIntervalUs=dt;
        if (dt>maxFrameIntervalUs) maxFrameIntervalUs=dt;
    }
    lastFrameDWT=now;
    haveLastFrameDWT=1U;
}

static void evaluateFaultMarkers(void)
{
    uint8_t activeA=0U, activeB=0U;
    for (uint32_t p=0U; p<3U; ++p) {
        float vRefA=baselineVoltageRMS_A[p];
        float vRefB=baselineVoltageRMS_B[p];
        float iRefA=baselineCurrentRMS_A[p];
        float iRefB=baselineCurrentRMS_B[p];
        /* Detect changes using phase RMS against previously acquired values. */
        if (vRefA>1.0f && voltageRMS_A[p] < (1.0f-SAG_THRESHOLD_FRAC)*vRefA)
            activeA=1U;
        if (vRefB>1.0f && voltageRMS_B[p] < (1.0f-SAG_THRESHOLD_FRAC)*vRefB)
            activeB=1U;
        if (fabsf(currentRMS_A[p]-iRefA) > CURRENT_CHANGE_FRAC*fmaxf(iRefA, MIN_BASELINE_CURRENT_A))
            activeA=1U;
        if (fabsf(currentRMS_B[p]-iRefB) > CURRENT_CHANGE_FRAC*fmaxf(iRefB, MIN_BASELINE_CURRENT_A))
            activeB=1U;
    }
    if (activeA && !faultObservedA) {
        ++faultEventCountA;
        if (!faultEverSeenA) firstFaultFrameA=receivedFrames;
        faultEverSeenA=1U;
    }
    if (activeB && !faultObservedB) {
        ++faultEventCountB;
        if (!faultEverSeenB) firstFaultFrameB=receivedFrames;
        faultEverSeenB=1U;
    }
    faultObservedA=activeA;
    faultObservedB=activeB;
}

static void processMonitorFrame(const float x[NUM_CHANNELS])
{
    /* Preserve all 12 synchronized values. No current/voltage estimator in Simulink. */
    for (uint32_t ch=0U; ch<NUM_CHANNELS; ++ch)
        cycleBuffer[ringIndex][ch]=x[ch];

    ringIndex=(ringIndex+1U)%CYCLE_SAMPLES;
    if (ringFill<CYCLE_SAMPLES) ++ringFill;
    historyFill=ringFill;
    if (ringFill<CYCLE_SAMPLES) return;

    /* Update every nominal 60-Hz cycle, not on every incoming byte. */
    ++samplesUntilRMS;
    samplesToNextRMS=CYCLE_SAMPLES-samplesUntilRMS;
    if (samplesUntilRMS<CYCLE_SAMPLES) return;
    samplesUntilRMS=0U;
    samplesToNextRMS=0U;
    ++completedCycles;
    lastCompletedRMSFrame=receivedFrames;

    float rms[NUM_CHANNELS];
    for (uint32_t ch=0U; ch<NUM_CHANNELS; ++ch) {
        float sumSq=0.0f;
        for (uint32_t k=0U; k<CYCLE_SAMPLES; ++k) {
            float z=cycleBuffer[k][ch];
            sumSq += z*z;
        }
        rms[ch]=sqrtf(sumSq/(float)CYCLE_SAMPLES);
    }
    for (uint32_t p=0U; p<3U; ++p) {
        voltageRMS_A[p]=rms[p];
        currentRMS_A[p]=rms[p+3U];
        voltageRMS_B[p]=rms[p+6U];
        currentRMS_B[p]=rms[p+9U];
    }

    /* GFL controller ramps during 0-0.2s, so do not learn its startup current. */
    if (!baselineReady) {
        if (receivedFrames>=BASELINE_START_FRAME) {
            for (uint32_t p=0U; p<3U; ++p) {
                baselineVoltageRMS_A[p]+=voltageRMS_A[p];
                baselineCurrentRMS_A[p]+=currentRMS_A[p];
                baselineVoltageRMS_B[p]+=voltageRMS_B[p];
                baselineCurrentRMS_B[p]+=currentRMS_B[p];
            }
            if (++baselineAccumCycles>=BASELINE_CYCLES) {
                for (uint32_t p=0U; p<3U; ++p) {
                    baselineVoltageRMS_A[p]/=(float)BASELINE_CYCLES;
                    baselineCurrentRMS_A[p]/=(float)BASELINE_CYCLES;
                    baselineVoltageRMS_B[p]/=(float)BASELINE_CYCLES;
                    baselineCurrentRMS_B[p]/=(float)BASELINE_CYCLES;
                }
                baselineReady=1U;
            }
        }
        return;
    }
    evaluateFaultMarkers();
}

static void sendStatus(void)
{
    uint32_t now=HAL_GetTick();
    uint8_t code=(linkOK && baselineReady) ? STATUS_NORMAL : STATUS_NOT_READY;
    /* Continue using old 0xA0 / 0xAF decoder protocol; never send a trip. */
    if (code==lastStatusSent && (uint32_t)(now-lastStatusMs)<STATUS_HEARTBEAT_MS) return;
    if (HAL_UART_Transmit(&hlpuart1, &code, 1U, 2U)==HAL_OK) {
        lastStatusMs=HAL_GetTick();
        lastStatusSent=code;
        ++statusTxCount;
    } else {
        ++txErrors;
    }
}

static void serviceLinkMonitor(void)
{
    uint32_t now=HAL_GetTick();
    if (linkOK && (uint32_t)(now-lastGoodFrameMs)>=LINK_GAP_MS) {
        uint32_t gapMs=(uint32_t)(now-lastGoodFrameMs);
        if (gapMs>largestLinkGapMs) largestLinkGapMs=gapMs;
        ++linkGapResets;
        linkOK=0U;
        streamReady=0U;
        /* A stale cycle must not be used as a fresh measurement. */
        ringFill=0U;
        historyFill=0U;
        ringIndex=0U;
        samplesUntilRMS=0U;
        samplesToNextRMS=0U;
        haveLastFrameDWT=0U;
        faultObservedA=0U;
        faultObservedB=0U;
        /* Keep learned baselines and "ever seen" evidence for diagnosis. */
    }
    if ((uint32_t)(now-lastRateMs)>=RATE_UPDATE_MS) {
        uint32_t elapsed=(uint32_t)(now-lastRateMs);
        uint32_t frames=receivedFrames-lastRateFrameCount;
        frameRateHz=(uint32_t)(((uint64_t)frames*1000ULL)/elapsed);
        lastRateMs=now;
        lastRateFrameCount=receivedFrames;
    }
}

/* CubeMX owns DMA1 Channel 1: HAL_UART_MspInit() in stm32g4xx_hal_msp.c
 * calls HAL_DMA_Init() and links its hdma_lpuart1_rx to hlpuart1.hdmarx.
 * The clocks must be on BEFORE MX_LPUART1_UART_Init(), which calls MSP init.
 * We do not manually create, reinitialize or link a second DMA handle here.
 * If CubeMX generated an MX_DMA_Init() function, its DMA1/DMAMUX clock
 * setup must likewise happen before MX_LPUART1_UART_Init(). */
static void Enable_DMA_Clocks(void)
{
    __HAL_RCC_DMA1_CLK_ENABLE();
    __HAL_RCC_DMAMUX1_CLK_ENABLE();
}

static void startDMAReceive(void)
{
    /* The UART receiver is never polled byte by byte. DMA captures bytes while
     * the CPU computes RMS and sends the single-byte status reply. */
    dmaReadPos=0U;
    parserState=0U;
    payloadCount=0U;
    /* If this fails, verify CubeMX-generated HAL_UART_MspInit() contains
     * __HAL_LINKDMA(uartHandle, hdmarx, hdma_lpuart1_rx). */
    if (hlpuart1.hdmarx == NULL) Error_Handler();
    if (HAL_UART_Receive_DMA(&hlpuart1,dmaRxBuffer,DMA_RX_BUFFER_BYTES)!=HAL_OK) {
        ++dmaRestartErrors;
        Error_Handler();
    }
}

/* Called once per received byte, regardless of DMA-buffer boundaries. */
static void feedRxByte(uint8_t b)
{
    if (parserState==0U) {
        if (b==0xAAU) parserState=1U;
        return;
    }
    if (parserState==1U) {
        if (b==0x55U) { parserState=2U; payloadCount=0U; }
        else parserState=(b==0xAAU) ? 1U : 0U;
        return;
    }
    rxPayload[payloadCount++]=b;
    if (payloadCount<UART_PAYLOAD_BYTES) return;
    parserState=0U;
    payloadCount=0U;
    float x[NUM_CHANNELS];
    memcpy(x,rxPayload,UART_PAYLOAD_BYTES); /* STM32G474RE is little-endian. */
    if (!validMeasurements(x)) { ++invalidFrames; return; }
    ++receivedFrames;
    lastGoodFrameMs=HAL_GetTick();
    streamReady=1U;
    linkOK=1U;
    updateFrameTiming();
    updateRawMeasurements(x);
    processMonitorFrame(x);
}

static void pollDMA(void)
{
    if (hlpuart1.hdmarx==NULL) return;
    /* In CIRCULAR DMA, the current write offset comes from remaining count. */
    uint16_t writePos=(uint16_t)(DMA_RX_BUFFER_BYTES-__HAL_DMA_GET_COUNTER(hlpuart1.hdmarx));
    if (writePos>=DMA_RX_BUFFER_BYTES) writePos=0U;
    uint16_t backlog=(uint16_t)((writePos>=dmaReadPos) ? (uint32_t)(writePos-dmaReadPos) :
        (DMA_RX_BUFFER_BYTES-(uint32_t)dmaReadPos+(uint32_t)writePos));
    if (backlog>maxDmaBacklogBytes) maxDmaBacklogBytes=backlog;
    while (dmaReadPos!=writePos) {
        uint8_t b=dmaRxBuffer[dmaReadPos];
        dmaReadPos=(uint16_t)((dmaReadPos+1U)%DMA_RX_BUFFER_BYTES);
        ++dmaBytesProcessed;
        feedRxByte(b);
    }
}

/* If an UART error stops the DMA channel, restart it from foreground code. */
void HAL_UART_ErrorCallback(UART_HandleTypeDef *huart)
{
    if (huart->Instance==LPUART1) {
        ++uartErrors;
        dmaErrorPending=1U;
    }
}

static void serviceDMARecovery(void)
{
    if (!dmaErrorPending && !__HAL_UART_GET_FLAG(&hlpuart1,UART_FLAG_ORE)) return;
    dmaErrorPending=0U;
    /* Process buffered bytes first; the in-flight partial frame is discarded. */
    pollDMA();
    (void)HAL_UART_AbortReceive(&hlpuart1);
    __HAL_UART_CLEAR_OREFLAG(&hlpuart1);
    ++dmaRestartCount;
    startDMAReceive();
}

/* USER CODE END 0 */

/**
  * @brief  Application entry point.
  * @retval int
  */
int main(void)
{
  /* USER CODE BEGIN 1 */
  /* USER CODE END 1 */

  HAL_Init();
  /* USER CODE BEGIN Init */
  /* USER CODE END Init */

  SystemClock_Config();
  /* USER CODE BEGIN SysInit */
  /* USER CODE END SysInit */

  MX_GPIO_Init();
  Enable_DMA_Clocks();  /* Must precede UART MSP initialization. */
  MX_LPUART1_UART_Init();

  /* USER CODE BEGIN 2 */
  /* Keep trip disabled; test the new high-rate measurement path only. */
  HAL_GPIO_WritePin(TRIP_LED_GPIO_Port, TRIP_LED_Pin, GPIO_PIN_RESET);
  timerClockHz=HAL_RCC_GetHCLKFreq();
  CoreDebug->DEMCR |= CoreDebug_DEMCR_TRCENA_Msk;
  DWT->CYCCNT=0U;
  DWT->CTRL |= DWT_CTRL_CYCCNTENA_Msk;
  lastRateMs=HAL_GetTick();
  startDMAReceive();
  sendStatus();
  /* USER CODE END 2 */

  /* Infinite loop */
  /* USER CODE BEGIN WHILE */
  while (1)
  {
    /* USER CODE END WHILE */
    /* USER CODE BEGIN 3 */
    pollDMA();
    serviceDMARecovery();
    serviceLinkMonitor();
    sendStatus();
  }
  /* USER CODE END 3 */
}

/**
  * @brief System Clock Configuration
  * @retval None
  */
void SystemClock_Config(void)
{
  /* HSI 16 MHz / 4 * 40 / 2 = SYSCLK 80 MHz. Conservative G474 Range 1.
   * This should be mirrored in the .ioc Clock Configuration before a CubeMX
   * regeneration. Do not edit clock tree independently in two places. */
  RCC_OscInitTypeDef RCC_OscInitStruct={0};
  RCC_ClkInitTypeDef RCC_ClkInitStruct={0};
  if (HAL_PWREx_ControlVoltageScaling(PWR_REGULATOR_VOLTAGE_SCALE1)!=HAL_OK)
      Error_Handler();
  RCC_OscInitStruct.OscillatorType=RCC_OSCILLATORTYPE_HSI;
  RCC_OscInitStruct.HSIState=RCC_HSI_ON;
  RCC_OscInitStruct.HSICalibrationValue=RCC_HSICALIBRATION_DEFAULT;
  RCC_OscInitStruct.PLL.PLLState=RCC_PLL_ON;
  RCC_OscInitStruct.PLL.PLLSource=RCC_PLLSOURCE_HSI;
  RCC_OscInitStruct.PLL.PLLM=RCC_PLLM_DIV4;
  RCC_OscInitStruct.PLL.PLLN=40;
  RCC_OscInitStruct.PLL.PLLP=RCC_PLLP_DIV2;
  RCC_OscInitStruct.PLL.PLLQ=RCC_PLLQ_DIV2;
  RCC_OscInitStruct.PLL.PLLR=RCC_PLLR_DIV2;
  if (HAL_RCC_OscConfig(&RCC_OscInitStruct)!=HAL_OK) Error_Handler();
  RCC_ClkInitStruct.ClockType=RCC_CLOCKTYPE_HCLK|RCC_CLOCKTYPE_SYSCLK
                              |RCC_CLOCKTYPE_PCLK1|RCC_CLOCKTYPE_PCLK2;
  RCC_ClkInitStruct.SYSCLKSource=RCC_SYSCLKSOURCE_PLLCLK;
  RCC_ClkInitStruct.AHBCLKDivider=RCC_SYSCLK_DIV1;
  RCC_ClkInitStruct.APB1CLKDivider=RCC_HCLK_DIV1;
  RCC_ClkInitStruct.APB2CLKDivider=RCC_HCLK_DIV1;
  if (HAL_RCC_ClockConfig(&RCC_ClkInitStruct,FLASH_LATENCY_4)!=HAL_OK)
      Error_Handler();
}

/**
  * @brief LPUART1 Initialization Function
  * @retval None
  */
static void MX_LPUART1_UART_Init(void)
{
  /* USER CODE BEGIN LPUART1_Init 0 */
  /* USER CODE END LPUART1_Init 0 */
  /* USER CODE BEGIN LPUART1_Init 1 */
  /* USER CODE END LPUART1_Init 1 */
  hlpuart1.Instance=LPUART1;
  hlpuart1.Init.BaudRate=UART_TEST_BAUD;
  hlpuart1.Init.WordLength=UART_WORDLENGTH_8B;
  hlpuart1.Init.StopBits=UART_STOPBITS_1;
  hlpuart1.Init.Parity=UART_PARITY_NONE;
  hlpuart1.Init.Mode=UART_MODE_TX_RX;
  hlpuart1.Init.HwFlowCtl=UART_HWCONTROL_NONE;
  hlpuart1.Init.OneBitSampling=UART_ONE_BIT_SAMPLE_DISABLE;
  hlpuart1.Init.ClockPrescaler=UART_PRESCALER_DIV1;
  hlpuart1.AdvancedInit.AdvFeatureInit=UART_ADVFEATURE_NO_INIT;
  if (HAL_UART_Init(&hlpuart1)!=HAL_OK) Error_Handler();
  if (HAL_UARTEx_SetTxFifoThreshold(&hlpuart1,UART_TXFIFO_THRESHOLD_1_8)!=HAL_OK)
      Error_Handler();
  if (HAL_UARTEx_SetRxFifoThreshold(&hlpuart1,UART_RXFIFO_THRESHOLD_1_8)!=HAL_OK)
      Error_Handler();
  if (HAL_UARTEx_DisableFifoMode(&hlpuart1)!=HAL_OK) Error_Handler();
  /* USER CODE BEGIN LPUART1_Init 2 */
  /* USER CODE END LPUART1_Init 2 */
}

/**
  * @brief GPIO Initialization Function
  * @retval None
  */
static void MX_GPIO_Init(void)
{
  GPIO_InitTypeDef GPIO_InitStruct={0};
  /* USER CODE BEGIN MX_GPIO_Init_1 */
  /* USER CODE END MX_GPIO_Init_1 */
  __HAL_RCC_GPIOA_CLK_ENABLE();
  HAL_GPIO_WritePin(TRIP_LED_GPIO_Port,TRIP_LED_Pin,GPIO_PIN_RESET);
  GPIO_InitStruct.Pin=TRIP_LED_Pin;
  GPIO_InitStruct.Mode=GPIO_MODE_OUTPUT_PP;
  GPIO_InitStruct.Pull=GPIO_NOPULL;
  GPIO_InitStruct.Speed=GPIO_SPEED_FREQ_LOW;
  HAL_GPIO_Init(TRIP_LED_GPIO_Port,&GPIO_InitStruct);
  /* USER CODE BEGIN MX_GPIO_Init_2 */
  /* USER CODE END MX_GPIO_Init_2 */
}

/* USER CODE BEGIN 4 */
/* USER CODE END 4 */

/**
  * @brief Error Handler
  * @retval None
  */
void Error_Handler(void)
{
  /* USER CODE BEGIN Error_Handler_Debug */
  __disable_irq();
  while (1) {}
  /* USER CODE END Error_Handler_Debug */
}

#ifdef USE_FULL_ASSERT
void assert_failed(uint8_t *file,uint32_t line)
{
  /* USER CODE BEGIN 6 */
  (void)file;
  (void)line;
  /* USER CODE END 6 */
}
#endif
