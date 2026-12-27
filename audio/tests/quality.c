/* Native FIR and fractional-phase checks. These measurements use the
   production C ABI and tests/interp.c, never the filter design program. */
#include "cl48.h"
#include "coeffs.h"
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d failed %s\n",__FILE__,__LINE__,#x); exit(1); } } while(0)
#define LENGTH(a) (sizeof(a)/sizeof((a)[0]))
enum { UP=147, DOWN=160, FS=48000, OUT=44100, NYQUIST=OUT/2, MAX_TAPS=144 };
static const double tau=6.28318530717958647693;
static const uint64_t tick=UINT64_C(1)<<32, unit=UINT64_C(147)<<32;
static const unsigned taps[]={SRC_FAST_TAPS,SRC_HIFI_TAPS,SRC_LINEAR_TAPS};
static const char *names[]={"fast","hifi","linear"};
static const unsigned edges[]={18000,20000,20000}, limits[]={90,110,110};
static const double max_delay_us[]={70,80,1501};

extern const char *interp(unsigned,unsigned,float *,unsigned,const float *,uint64_t,uint64_t,unsigned);
extern int exact_ticks(unsigned,unsigned);

static const float *row(unsigned q, unsigned p) {
    return q==0 ? src_fast[p] : q==1 ? src_hifi[p] : src_linear[p];
}

static float sample(void) {
    static uint32_t state=20483;
    state=state*1664525u+1013904223u;
    return (state>>8)*0x1p-23f-1;
}

static double mag2(double complex v) {
    return creal(v)*creal(v)+cimag(v)*cimag(v);
}

static double db(double magnitude) {
    return 20*log10(fmax(magnitude,1e-20));
}

/* 321 is larger than the entire impulse response and coprime to 160.
   The 160 impulses cover every lag of each of the 147 phases exactly once. */
static void impulses(cl48 *s, unsigned q) {
    enum { GAP=321 };
    float io[GAP*DOWN]={0};
    unsigned char seen[UP][MAX_TAPS]={{0}};
    for (unsigned i=0;i<DOWN;i++) io[GAP*i]=1;
    CHECK(cl48_taps(s)==taps[q] && taps[q]<=MAX_TAPS);
    CHECK(cl48_interleaved(s,io,LENGTH(io))==GAP*UP);
    unsigned actual=0;
    for (unsigned j=0;j<GAP*UP;j++) {
        unsigned lag=((j*DOWN)/UP)%GAP, p=j*DOWN%UP;
        if (lag>=taps[q]) CHECK(io[j]==0);
        else {
            CHECK(!seen[p][lag]);
            seen[p][lag]=1;
            CHECK(io[j]==row(q,p)[taps[q]-1-lag]);
            ++actual;
        }
    }
    CHECK(actual==UP*taps[q]);
}

typedef struct {
    double complex gain[FS/2+1];
    double rms[FS/2+1];
    double delay;
} spectrum;

/* Evaluate each phase polynomial at every integer Hz. Demodulating the
   fractional delay leaves the desired complex gain in the phase average
   and image power in the residual variance. */
static void sweep(unsigned q, spectrum *spec) {
    double ripple=0,images=0,alias=0;
    for (unsigned f=0;f<=FS/2;f++) {
        double w=-tau*f/FS;
        double c=cos(w),s=sin(w);
        double complex shift=cos(w/UP)+I*sin(w/UP), rotation=1, mean=0;
        double sum=0;
        for (unsigned p=0;p<UP;p++) {
            const float *h=row(q,p);
            double re=0,im=0;
            for (unsigned k=0;k<taps[q];k++) {
                double next=re*c-im*s+h[k];
                im=re*s+im*c;
                re=next;
            }
            double complex delta=(re+I*im)*rotation-mean;
            mean+=delta/(p+1);
            sum+=mag2(delta)*p/(p+1);
            rotation*=shift;
        }
        CHECK(isfinite(sum) && isfinite(cabs(mean)));
        spec->gain[f]=mean;
        spec->rms[f]=sqrt(mag2(mean)+sum/UP);
        if (f<=edges[q]) {
            ripple=fmax(ripple,fabs(db(cabs(mean))));
            images=fmax(images,sqrt(sum/UP)/cabs(mean));
        }
        if (f>=NYQUIST) alias=fmax(alias,spec->rms[f]);
    }
    double complex weighted=0;
    for (unsigned p=0;p<UP;p++) {
        const float *h=row(q,p);
        for (unsigned k=0;k<taps[q];k++) {
            double age=taps[q]-1-k+p/(double)UP;
            weighted+=h[k]*age*cexp(-I*tau*1000*age/FS);
        }
    }
    spec->delay=creal(weighted/(UP*spec->gain[1000]));
    printf("%s 1 Hz sweep, ripple %.6f dB, images %.2f dBc, aliases %.2f dB, 1 kHz delay %.3f us\n",
           names[q],ripple,db(images),db(alias),spec->delay*1e6/FS);
    CHECK(ripple<=.002 && db(images)<=-(double)limits[q] && db(alias)<=-(double)limits[q]);
    CHECK(spec->delay>=0 && spec->delay*1e6/FS<=max_delay_us[q]);
}

static void fixed_noise(unsigned q, unsigned flags) {
    enum { N=16384, CHANNELS=8 };
    static float src[(N+MAX_TAPS)*CHANNELS],io[N*CHANNELS];
    const unsigned history=taps[q]-1;
    float *in=src+history*CHANNELS;
    memset(src,0,sizeof src);
    for (unsigned i=0;i<N*CHANNELS;i++) in[i]=i%CHANNELS==1 ? 0 : sample();
    memcpy(io,in,sizeof io);
    cl48 *s=cl48_create(CHANNELS,2,(cl48_quality)q,flags);
    CHECK(s);
    size_t m=cl48_interleaved(s,io,N);
    CHECK(m==(N*UP+DOWN-1)/DOWN);
    cl48_stats stats=cl48_counters(s);
    CHECK(stats.dispatched && stats.dispatched==stats.completed+stats.recomputed);
    for (unsigned j=0;j<m;j++) {
        const float *h=row(q,j*DOWN%UP);
        for (unsigned ch=0;ch<CHANNELS;ch++) {
            double ref=0;
            for (unsigned k=0;k<taps[q];k++)
                ref+=(double)h[k]*src[(j*DOWN/UP+k)*CHANNELS+ch];
            CHECK(fabs(io[j*CHANNELS+ch]-ref)<2e-6);
        }
        CHECK(io[j*CHANNELS+1]==0);
    }
    cl48_destroy(s);
}

/* Quadrature avoids cancellation at Nyquist. Ignore two full periods
   during startup. Check delay independently from a 20 Hz phase slope. */
static void fixed_tones(unsigned q, unsigned flags, const spectrum *spec) {
    static const unsigned freqs[]={0,20,990,1000,1010,10000,18000,19000,20000,
                                   21000,22000,22050,22051,22100,22500,23000,23500,23999};
    double complex low[UP]={0};
    cl48 *s=cl48_create(2,1,(cl48_quality)q,flags);
    CHECK(s);
    for (unsigned z=0;z<LENGTH(freqs);z++) {
        unsigned f=freqs[z];
        float io[34*DOWN*2];
        for (unsigned j=0;j<34*DOWN;j++) {
            double w=tau*f*j/FS;
            io[2*j]=(float)cos(w);
            io[2*j+1]=(float)sin(w);
        }
        cl48_reset(s);
        CHECK(cl48_interleaved(s,io,34*DOWN)==34*UP);
        double complex gain=0,phases[UP]={0};
        double power=0;
        for (unsigned j=2*UP;j<34*UP;j++) {
            double complex y=(io[2*j]+I*(double)io[2*j+1])*cexp(-I*tau*f*j/OUT);
            phases[j%UP]+=y;
            gain+=y;
            power+=mag2(y);
        }
        gain/=32*UP;
        double rms=sqrt(power/(32*UP));
        CHECK(cabs(gain-spec->gain[f])<2e-6 && fabs(rms-spec->rms[f])<2e-6);
        if (f<=edges[q]) CHECK(fabs(db(cabs(gain)))<.002);
        if (f>=NYQUIST) CHECK(db(rms)<-(double)limits[q]);
        if (f==990) memcpy(low,phases,sizeof low);
        if (f==1010)
            for (unsigned p=0;p<UP;p++)
                CHECK(fabs(-carg(phases[p]/low[p])*FS/(tau*20)-spec->delay)<.005);
    }
    cl48_destroy(s);
}

static void fixed(unsigned q) {
    static spectrum spec;
    sweep(q,&spec);
    for (unsigned flags=0;flags<=1;flags++) {
        cl48 *s=cl48_create(1,1,(cl48_quality)q,flags);
        CHECK(s);
        impulses(s,q);
        cl48_destroy(s);
        fixed_noise(q,flags);
        fixed_tones(q,flags,&spec);
    }
}

static uint64_t step_at(int ppm) {
    return (DOWN*tick*(1000000+ppm)+500000)/1000000;
}

/* Independent Lagrange basis evaluated in double precision. */
static double reference(unsigned q, const float *x, uint64_t t) {
    x+=t/unit;
    double phase=(double)(t%unit)/tick;
    unsigned first=phase<1 ? 0 : phase>=144 ? 143 : (unsigned)phase-1;
    double value=0;
    for (unsigned j=0;j<4;j++) {
        const float *h=row(q,first+j);
        double dot=0,weight=1;
        for (unsigned k=0;k<taps[q];k++) dot+=(double)h[k]*x[k];
        for (unsigned k=0;k<4;k++)
            if (j!=k) weight*=(phase-first-k)/((double)j-k);
        value+=dot*weight;
    }
    return value;
}

static void async_noise(unsigned q, unsigned flags) {
    int status=exact_ticks(q,flags);
    if (!status && flags!=CL48_SCALAR) return;
    CHECK(status==1);
    const uint64_t starts[]={unit-1,11*unit+1,1,tick/2,tick-1};
    const int ppm[]={337,-911,0,0,0};
    for (unsigned trial=0;trial<LENGTH(starts);trial++) {
        const uint64_t r=starts[trial],step=step_at(ppm[trial]);
        unsigned n=trial<2 ? 8192 : UP;
        float input[10000],out[8192*7+2],slice[137];
        size_t words=(r+(n-1)*step)/unit+taps[q];
        CHECK(words<=LENGTH(input));
        for (unsigned i=0;i<words;i++) input[i]=sample();
        for (unsigned i=0;i<n*7+2;i++) out[i]=-123;
        CHECK(interp(q,flags,out+1,7,input,r,step,n));
        double power=0;
        CHECK(out[0]==-123 && out[n*7+1]==-123);
        for (unsigned i=0;i<n;i++) {
            for (unsigned j=1;j<7;j++) CHECK(out[1+7*i+j]==-123);
            double e=out[1+7*i]-reference(q,input,r+i*step);
            CHECK(fabs(e)<1.5e-5);
            power+=e*e;
        }
        CHECK(sqrt(power/n)<5e-7);
        for (unsigned i=0;i<n;i+=137) {
            uint64_t t=r+i*step;
            unsigned length=n-i>137 ? 137 : n-i;
            CHECK(interp(q,flags,slice,1,input+t/unit,t%unit,step,length));
            for (unsigned j=0;j<length;j++)
                CHECK(!memcmp(&slice[j],&out[1+7*(i+j)],sizeof(float)));
        }
    }
}

static void async_tones(unsigned q) {
    const int ppm[]={-2000,-500,-125,0,125,500,2000};
    const unsigned freqs[]={20,1000,10000,17900,18000,19900,20000,22050,22060,22080,
                            22100,22200,22500,23000,23500,23900};
    static float x[FS+512],cosine[OUT],sine[OUT];
    double ripple=0,images=0,alias=0;
    for (unsigned i=0;i<LENGTH(ppm);i++) {
        uint64_t step=step_at(ppm[i]);
        size_t words=(OUT-1)*step/unit+taps[q];
        CHECK(words<=LENGTH(x));
        double fs=(double)OUT*step/unit;
        for (unsigned k=0;k<LENGTH(freqs);k++) {
            unsigned f=freqs[k];
            /* Supply real pre-roll samples to avoid FIR startup transients. */
            for (size_t j=0;j<words;j++) x[j]=(float)cos(tau*f*((double)j+1-taps[q])/fs);
            CHECK(interp(q,0,cosine,1,x,0,step,OUT));
            for (size_t j=0;j<words;j++) x[j]=(float)sin(tau*f*((double)j+1-taps[q])/fs);
            CHECK(interp(q,0,sine,1,x,0,step,OUT));
            double complex carrier=0;
            double power=0,residual=0;
            for (unsigned j=0;j<OUT;j++) {
                double complex y=(cosine[j]+I*(double)sine[j])*cexp(-I*tau*f*j/OUT);
                double complex delta=y-carrier;
                carrier+=delta/(j+1);
                residual+=mag2(delta)*j/(j+1);
                power+=mag2(y);
            }
            CHECK(isfinite(power) && power>0 && isfinite(residual));
            if (f<=edges[q]) {
                ripple=fmax(ripple,fabs(db(sqrt(power/OUT))));
                images=fmax(images,sqrt(residual/OUT)/cabs(carrier));
            }
            if (f>=NYQUIST) alias=fmax(alias,sqrt(power/OUT));
        }
    }
    printf("%s 7 clock rates, ripple %.6f dB, images %.2f dBc, aliases %.2f dB\n",
           names[q],ripple,db(images),db(alias));
    CHECK(ripple<.01 && db(images)<(q==0?-85:-105) && db(alias)<(q==0?-80:-95));
}

int main(int argc, char **argv) {
    CHECK(argc==2 && (!strcmp(argv[1],"fixed") || !strcmp(argv[1],"async")));
    for (unsigned q=0;q<3;q++) {
        if (!strcmp(argv[1],"fixed")) fixed(q);
        else {
            for (unsigned flag=1;flag<=4;flag*=2) async_noise(q,flag);
            async_tones(q);
        }
    }
    return 0;
}
