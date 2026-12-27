import Rounding

open CLean.Rounding
set_option exponentiation.threshold 600

-- Both zeros, the subnormal range, the first normal, signs and specials.
example : decode 0 = some 0 := by decide +kernel
example : decode 0x80000000 = some 0 := by decide +kernel
example : decode 1 = some 1 := by decide +kernel
example : decode 0x007fffff = some (2^23 - 1) := by decide +kernel
example : decode 0x00800000 = some (2^23) := by decide +kernel
example : decode 0x3f800000 = some (2^149) := by decide +kernel
example : decode 0xbf800000 = some (-(2^149)) := by decide +kernel
example : decode 0x7f7fffff = some ((2^24-1)*2^253) := by decide +kernel
example : decode 0x7f800000 = none := by decide +kernel
example : decode 0x7fc00000 = none := by decide +kernel

-- Halfway down/up, gradual underflow, carry into a new binade and overflow.
example : round32 (2^148) = some 0 := by decide +kernel
example : round32 (-3*2^148) = some (-2) := by decide +kernel
example : round32 ((2^24-1)*2^148) = some (2^23) := by decide +kernel
example : round32 (2^298 - 2^273) = some (2^149) := by decide +kernel
example : round32 (2^298 + 2^274) = some (2^149) := by decide +kernel
example : round32 (2^298 + 3*2^274) = some (2^149 + 2^127) := by decide +kernel
example : round32 ((threshold : Int)-1) = some ((2^24-1)*2^253) := by decide +kernel
example : round32 threshold = none := by decide +kernel
example : round32 (-(threshold : Int)) = none := by decide +kernel

-- (1+2^-23) * (1-2^-23) rounds to 1 before subtracting 1.
-- A fused operation would give the nonzero answer on the next line.
example : ops.add (decode 0xbf800000) (ops.mul (decode 0x3f800001)
    (decode 0x3f7ffffe)) = some 0 := by decide +kernel
example : round32 (-(2^252)) = some (-(2^103)) := by decide +kernel
example : ops.mul (decode 0x7f7fffff) (decode 0x40000000) = none := by decide +kernel
example : ops.sub (decode 0x00800000) (decode 0x007fffff) = some 1 := by decide +kernel
