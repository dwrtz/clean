/* Bind asynchronous push and pull integer expressions to the Async48 model.
 * This is a deliberately narrow source extractor. The unparsed context
 * (including ABI declarations, surrounding control flow and the
 * FRAME_UNIT macro) must match the reviewed template. The seven variable
 * expressions are removed from that digest and translated. The driver
 * separately checks transfers.h using the general counted-loop frontend.
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define STREAM "examples/audio/src/async_stream.inc"
#define CONTEXT "f4a4f16572cf3e3ab6198c8f0c2825b9a63f4c7a44230b69c773751855c2f830"

enum location { OVERFLOW, TICK, TAKE, READ, PHASE, NEED, REJECT, NEXPR };
struct site { const char *anchor, *signature, *suffix; };
static const struct site sites[NEXPR] = {
    [OVERFLOW] = {"uint32_t r=atomic_load_explicit(&s->read,memory_order_acquire);\n    if (",
                  "cOverflow (n cap w r : UInt32) : Prop := ", ""},
    [TICK]  = {"uint64_t end=", "cTick (r s m : UInt64) : UInt64 := ", ""},
    [TAKE]  = {"unsigned n=(unsigned)", "cTake (t : UInt64) : UInt32 := (", ").toUInt32"},
    [READ]  = {"read+=", "cRead (x n : UInt32) : UInt32 := x + ", ""},
    [PHASE] = {"clock.r=", "cPhase (t : UInt64) : UInt64 := ", ""},
    [NEED]  = {"unsigned n=(unsigned)", "cNeed (r s m : UInt64) : UInt32 := (", ").toUInt32"},
    [REJECT]= {"if (", "cReject (n avail : UInt32) : Prop := ", ""}
};

struct parser {
    const char *p;
    FILE *out;
    enum location loc;
    unsigned tokens;
};

static int match(struct parser *p, const char *s) {
    p->p += strspn(p->p, " \t");
    size_t n = strlen(s);
    if (strncmp(p->p, s, n) != 0) return 0;
    p->p += n;
    return 1;
}

/* Generate fully parenthesized Lean terms using C precedence. A product
 * involving two 32-bit operands cannot be lifted to UInt64 before evaluation.
 * Reject such a subexpression. Division is only allowed by FRAME_UNIT. */
static int expression(struct parser *p, unsigned precedence) {
    if (++p->tokens > 48) return 0;
    int width = 0;
    if (match(p, "(")) {
        fputs("(",p->out);
        width = expression(p, 0);
        if (!width || !match(p, ")")) return 0;
        fputs(")",p->out);
    } else {
        struct leaf { const char *c, *lean; int width; unsigned locations; };
        static const struct leaf names[] = {
            {"clock.r", "r", 64, 1<<TICK},
            {"clock.step", "s", 64, 1<<TICK},
            {"z->phase", "r", 64, 1<<NEED},
            {"z->step", "s", 64, 1<<NEED},
            {"m", "m", 32, (1<<TICK)|(1<<NEED)},
            {"end", "t", 64, (1<<TAKE)|(1<<PHASE)},
            {"FRAME_UNIT", "(631360192512 : UInt64)", 64, (1<<TAKE)|(1<<PHASE)|(1<<NEED)},
            {"n", "n", 32, 1<<READ},
            {"0","0",1,~0u}, {"1","1",1,~0u}
        };
        for (size_t i=0; i<sizeof(names)/sizeof(*names); ++i) {
            const struct leaf *a = names + i;
            if ((a->locations & (1u<<p->loc)) && match(p, a->c)) {
                width = a->width;
                fputs(a->lean, p->out);
                break;
            }
        }
        if (!width) return 0;
    }
    for (;;) {
        p->p += strspn(p->p, " \t");
        char op = *p->p;
        unsigned prec = op == '+' ? 1 : op == '*' || op == '/' || op == '%' ? 2 : 0;
        if (prec <= precedence) return width;
        if (op == '+' && p->p[1] == '+') return 0;
        ++p->p;
        fprintf(p->out, " %c (", op);
        int rhs;
        if (op == '/' || op == '%') {
            if (p->loc == READ || !match(p, "FRAME_UNIT")) return 0;
            fputs("(631360192512 : UInt64)", p->out);
            rhs = 64;
        } else {
            rhs = expression(p, prec);
            if (!rhs) return 0;
        }
        fputc(')', p->out);
        if (rhs > width) width = rhs;
        if (width != (p->loc == READ ? 32 : 64)) return 0;
    }
}

static int guard(struct parser *p) {
    static const char *const ops[] = {">=", "<=", ">", "<"};
    if (!match(p,"n")) return 0;
    for (size_t i=0; i<sizeof(ops)/sizeof(*ops); ++i) {
        if (!match(p,ops[i])) continue;
        if (p->loc == OVERFLOW) {
            /* Both subtractions use 32-bit unsigned arithmetic. */
            if (!match(p,"cap") || !match(p,"-") || !match(p,"(uint32_t)") ||
                !match(p,"(") || !match(p,"w") || !match(p,"-") ||
                !match(p,"r") || !match(p,")")) return 0;
            fprintf(p->out,"n %s cap - (w - r)",ops[i]);
        } else {
            if (!match(p,"z->before")) return 0;
            fprintf(p->out,"n %s avail",ops[i]);
        }
        return 1;
    }
    return 0;
}

static int extract(FILE *out, FILE *context) {
    FILE *src = fopen(STREAM, "rb");
    if (!src) return 0;
    char buf[32768];
    size_t n = fread(buf, 1, sizeof(buf), src);
    int ok = !ferror(src) && n < sizeof(buf) && !memchr(buf, 0, n);
    if (fclose(src) || !ok) return 0;
    buf[n] = 0;
    const char *rest = buf;
    fputs("\nnamespace AsyncC\nopen Async48\n", out);
    for (int i=0; i<NEXPR; ++i) {
        const struct site *s = &sites[i];
        const char *anchor = strstr(rest, s->anchor);
        if (!anchor) return 0;
        const char *start = anchor + strlen(s->anchor);
        fwrite(rest, 1, (size_t)(start-rest), context);
        fputc(0, context);
        struct parser p = {.p=start, .out=out, .loc=i};
        fprintf(out,"def %s", s->signature);
        if (i == REJECT || i == OVERFLOW) {
            if (!guard(&p) || *p.p != ')') return 0;
        } else {
            /* The (unsigned) cast must cover the entire RHS. */
            if (i == TAKE || i == NEED) {
                if (!match(&p, "(") || !expression(&p,0) || !match(&p,")")) return 0;
            } else if (!expression(&p,0)) return 0;
            if (*p.p != ';') return 0;
        }
        fprintf(out, "%s\n",s->suffix);
        rest = p.p;
    }
    fputs(rest, context);
    return !ferror(out) && !ferror(context);
}

static int append(FILE *out, const char *name, int separate) {
    FILE *src = fopen(name, "rb");
    if (!src) return 0;
    unsigned char buf[8192];
    size_t n;
    while ((n=fread(buf,1,sizeof(buf),src)) != 0) {
        if (memchr(buf,0,n) || fwrite(buf,1,n,out) != n) {
            fclose(src);
            return 0;
        }
    }
    int ok = !ferror(src);
    if (separate) fputc(0,out);
    return fclose(src) == 0 && ok && !ferror(out);
}

static int context_ok(FILE *context) {
    static const char *const inputs[] = {
        "examples/audio/src/cl48.c", "examples/audio/include/cl48.h", "examples/audio/include/cl48_async.h",
        "examples/audio/src/kernels.h", "examples/audio/src/async_kernels.h", "examples/audio/src/coeffs.h"
    };
    for (size_t i=0; i<sizeof(inputs)/sizeof(*inputs); ++i)
        if (!append(context, inputs[i], 1)) return 0;
    /* sha256sum inherits the descriptor. A stream rewind alone can leave
       its kernel offset at EOF when the C library buffers the seek. */
    if (fflush(context) || lseek(fileno(context),0,SEEK_SET)!=0) return 0;
    FILE *digest = tmpfile();
    if (!digest) return 0;
    pid_t child = fork();
    if (!child) {
        if (dup2(fileno(context),STDIN_FILENO)<0 || dup2(fileno(digest),STDOUT_FILENO)<0)
            _exit(126);
        execlp("sha256sum", "sha256sum", (char *)0);
        _exit(127);
    }
    int status;
    pid_t result = -1;
    if (child>0) do result=waitpid(child,&status,0); while (result<0 && errno==EINTR);
    char hex[65] = {0};
    int ok = result>0 && WIFEXITED(status) && !WEXITSTATUS(status) &&
        !fseek(digest,0,SEEK_SET) && fread(hex,1,64,digest)==64;
    if (ok && strcmp(hex,CONTEXT)) {
        fprintf(stderr,"Unreviewed audio control flow, ABI or constants (%s)\n",hex);
        ok=0;
    }
    return fclose(digest)==0 && ok;
}

int clean_audio(const char *path) {
    FILE *out = fopen(path,"wx");
    if (!out) return 1;
    FILE *context = tmpfile();
    int ok = context && append(out, "examples/audio/proof/Async.lean", 0)
        && extract(out,context) && context_ok(context)
        && append(out,"toolchain/AudioBridge.lean",0)
        && append(out,"examples/audio/proof/Buffer.lean",0);
    if (context) fclose(context);
    if (fclose(out) || !ok) {
        fprintf(stderr,"Cannot bind the reviewed push, pull and tile expressions in " STREAM "\n");
        unlink(path);
        return 1;
    }
    return 0;
}
