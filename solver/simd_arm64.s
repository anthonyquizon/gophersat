//go:build arm64

#include "textflag.h"

// func scaleFloat64(s []float64, factor float64)
// Multiplies every element of s by factor using ARM64 NEON SIMD (4x2 = 8 float64s/iter).
TEXT ·scaleFloat64(SB), NOSPLIT, $0-32
	MOVD	s_base+0(FP), R0
	MOVD	s_len+8(FP), R1
	FMOVD	factor+24(FP), F0
	CMP	$0, R1
	BLE	done

	// Broadcast factor (F0 / V0.D[0]) to V1.D2
	VDUP	V0.D[0], V1.D2

	CMP	$8, R1
	BLT	tail2

loop8:
	MOVD	R0, R2
	VLD1.P	64(R0), [V2.D2, V3.D2, V4.D2, V5.D2]
	WORD	$0x6e61dc42	// FMUL V2.2D, V2.2D, V1.2D
	WORD	$0x6e61dc63	// FMUL V3.2D, V3.2D, V1.2D
	WORD	$0x6e61dc84	// FMUL V4.2D, V4.2D, V1.2D
	WORD	$0x6e61dca5	// FMUL V5.2D, V5.2D, V1.2D
	VST1.P	[V2.D2, V3.D2, V4.D2, V5.D2], 64(R2)
	SUB	$8, R1, R1
	CMP	$8, R1
	BGE	loop8

tail2:
	CMP	$2, R1
	BLT	tail1
loop2:
	MOVD	R0, R2
	VLD1.P	16(R0), [V2.D2]
	WORD	$0x6e61dc42	// FMUL V2.2D, V2.2D, V1.2D
	VST1.P	[V2.D2], 16(R2)
	SUB	$2, R1, R1
	CMP	$2, R1
	BGE	loop2

tail1:
	CMP	$0, R1
	BLE	done
	FMOVD	(R0), F2
	FMULD	F0, F2, F2
	FMOVD	F2, (R0)

done:
	RET
