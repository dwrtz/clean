#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n > 61 ? n - 61 : 0;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint64_t r2 = 0;
        uint64_t r3 = 0;
        uint64_t r4 = 0;
        uint64_t r5 = 0;
        for (; end - i >= 64; i += 64) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v8 = vld1q_u8(p + i + 58);
            uint8x16_t v16 = vmaxq_u8(v0, v8);
            uint8x16_t v24 = vminq_u8(v0, v8);
            uint8x16_t v32 = vsubq_u8(v16, v24);
            uint8x16_t v40 = vld1q_u8(p + i);
            uint8x16_t v48 = vmaxq_u8(v0, v40);
            uint8x16_t v56 = vminq_u8(v0, v40);
            uint8x16_t v64 = vsubq_u8(v48, v56);
            uint8x16_t v72 = vld1q_u8(p + i + 13);
            uint8x16_t v80 = vmaxq_u8(v0, v72);
            uint8x16_t v88 = vminq_u8(v0, v72);
            uint8x16_t v96 = vsubq_u8(v80, v88);
            uint8x16_t v2 = vld1q_u8(p + i + 93);
            uint8x16_t v10 = vld1q_u8(p + i + 90);
            uint8x16_t v18 = vmaxq_u8(v2, v10);
            uint8x16_t v26 = vminq_u8(v2, v10);
            uint8x16_t v34 = vsubq_u8(v18, v26);
            uint8x16_t v42 = vld1q_u8(p + i + 32);
            uint8x16_t v50 = vmaxq_u8(v2, v42);
            uint8x16_t v58 = vminq_u8(v2, v42);
            uint8x16_t v66 = vsubq_u8(v50, v58);
            uint8x16_t v74 = vld1q_u8(p + i + 45);
            uint8x16_t v82 = vmaxq_u8(v2, v74);
            uint8x16_t v90 = vminq_u8(v2, v74);
            uint8x16_t v98 = vsubq_u8(v82, v90);
            uint8x16_t v1 = vld1q_u8(p + i + 77);
            uint8x16_t v9 = vld1q_u8(p + i + 74);
            uint8x16_t v17 = vmaxq_u8(v1, v9);
            uint8x16_t v25 = vminq_u8(v1, v9);
            uint8x16_t v33 = vsubq_u8(v17, v25);
            uint8x16_t v41 = vld1q_u8(p + i + 16);
            uint8x16_t v49 = vmaxq_u8(v1, v41);
            uint8x16_t v57 = vminq_u8(v1, v41);
            uint8x16_t v65 = vsubq_u8(v49, v57);
            uint8x16_t v73 = vld1q_u8(p + i + 29);
            uint8x16_t v81 = vmaxq_u8(v1, v73);
            uint8x16_t v89 = vminq_u8(v1, v73);
            uint8x16_t v97 = vsubq_u8(v81, v89);
            uint8x16_t v3 = vld1q_u8(p + i + 109);
            uint8x16_t v11 = vld1q_u8(p + i + 106);
            uint8x16_t v19 = vmaxq_u8(v3, v11);
            uint8x16_t v27 = vminq_u8(v3, v11);
            uint8x16_t v35 = vsubq_u8(v19, v27);
            uint8x16_t v43 = vld1q_u8(p + i + 48);
            uint8x16_t v51 = vmaxq_u8(v3, v43);
            uint8x16_t v59 = vminq_u8(v3, v43);
            uint8x16_t v67 = vsubq_u8(v51, v59);
            uint8x16_t v75 = vld1q_u8(p + i + 61);
            uint8x16_t v83 = vmaxq_u8(v3, v75);
            uint8x16_t v91 = vminq_u8(v3, v75);
            uint8x16_t v99 = vsubq_u8(v83, v91);
            r0 += vaddlvq_u8(v32);
            if (vmaxvq_u8(v32) > r1) r1 = vmaxvq_u8(v32);
            r2 += vaddlvq_u8(v64);
            if (vmaxvq_u8(v64) > r3) r3 = vmaxvq_u8(v64);
            r4 += vaddlvq_u8(v96);
            if (vmaxvq_u8(v96) > r5) r5 = vmaxvq_u8(v96);
            r0 += vaddlvq_u8(v34);
            if (vmaxvq_u8(v34) > r1) r1 = vmaxvq_u8(v34);
            r2 += vaddlvq_u8(v66);
            if (vmaxvq_u8(v66) > r3) r3 = vmaxvq_u8(v66);
            r4 += vaddlvq_u8(v98);
            if (vmaxvq_u8(v98) > r5) r5 = vmaxvq_u8(v98);
            r0 += vaddlvq_u8(v33);
            if (vmaxvq_u8(v33) > r1) r1 = vmaxvq_u8(v33);
            r2 += vaddlvq_u8(v65);
            if (vmaxvq_u8(v65) > r3) r3 = vmaxvq_u8(v65);
            r4 += vaddlvq_u8(v97);
            if (vmaxvq_u8(v97) > r5) r5 = vmaxvq_u8(v97);
            r0 += vaddlvq_u8(v35);
            if (vmaxvq_u8(v35) > r1) r1 = vmaxvq_u8(v35);
            r2 += vaddlvq_u8(v67);
            if (vmaxvq_u8(v67) > r3) r3 = vmaxvq_u8(v67);
            r4 += vaddlvq_u8(v99);
            if (vmaxvq_u8(v99) > r5) r5 = vmaxvq_u8(v99);
        }
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 58);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            uint8x16_t v5 = vld1q_u8(p + i);
            uint8x16_t v6 = vmaxq_u8(v0, v5);
            uint8x16_t v7 = vminq_u8(v0, v5);
            uint8x16_t v8 = vsubq_u8(v6, v7);
            uint8x16_t v9 = vld1q_u8(p + i + 13);
            uint8x16_t v10 = vmaxq_u8(v0, v9);
            uint8x16_t v11 = vminq_u8(v0, v9);
            uint8x16_t v12 = vsubq_u8(v10, v11);
            r0 += vaddlvq_u8(v4);
            if (vmaxvq_u8(v4) > r1) r1 = vmaxvq_u8(v4);
            r2 += vaddlvq_u8(v8);
            if (vmaxvq_u8(v8) > r3) r3 = vmaxvq_u8(v8);
            r4 += vaddlvq_u8(v12);
            if (vmaxvq_u8(v12) > r5) r5 = vmaxvq_u8(v12);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 58];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            uint8_t v5 = p[i];
            uint8_t v6 = v0 > v5 ? v0 : v5;
            uint8_t v7 = v0 < v5 ? v0 : v5;
            uint8_t v8 = v6 - v7;
            uint8_t v9 = p[i + 13];
            uint8_t v10 = v0 > v9 ? v0 : v9;
            uint8_t v11 = v0 < v9 ? v0 : v9;
            uint8_t v12 = v10 - v11;
            r0 += v4;
            if (v4 > r1) r1 = v4;
            r2 += v8;
            if (v8 > r3) r3 = v8;
            r4 += v12;
            if (v12 > r5) r5 = v12;
        }
        out[0] = r0;
        out[1] = r1;
        out[2] = r2;
        out[3] = r3;
        out[4] = r4;
        out[5] = r5;
    }
}
