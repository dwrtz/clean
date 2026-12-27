/* Stream raw interleaved f32le from stdin at 48 kHz to stdout at 44.1 kHz. */
#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

_Static_assert(sizeof(float) == 4, "f32le needs 32-bit floats");

static void usage(FILE *out)
{
    fputs("Usage: cl48 [-c channels] [-t threads] [-b frames] [-q fast|hifi|linear]\n"
          "            [--spin] [--tail] [--stats]\n"
          "Convert interleaved f32le from 48000 Hz (stdin) to 44100 Hz (stdout).\n"
          "Defaults: -c 2 -t 1 -b 128 -q hifi. Frames limits each read to 1..65536\n"
          "frames. Short reads are processed immediately. --tail drains the FIR.\n"
          "--spin dedicates helper CPUs. --stats prints counters to stderr.\n", out);
}

static unsigned number(const char *s, unsigned max)
{
    if (*s < '0' || *s > '9') return 0;
    char *end;
    errno = 0;
    unsigned long n = strtoul(s, &end, 10);
    return errno || *end || n > max ? 0 : (unsigned)n;
}

/* In both directions, the common little-endian case optimizes to a no-op. */
static void swap_if_big_endian(unsigned char *data, size_t bytes)
{
    const uint16_t one = 1;
    if (*(const unsigned char *)&one == 1) return;
    for (size_t i = 0; i < bytes; i += 4) {
        unsigned char a = data[i], b = data[i+1];
        data[i] = data[i+3];
        data[i+1] = data[i+2];
        data[i+2] = b;
        data[i+3] = a;
    }
}

static int convert(cl48 *s, float *io, size_t frames, size_t stride, uint64_t *out)
{
    unsigned char *data = (unsigned char *)io;
    swap_if_big_endian(data, frames * stride);
    size_t n = cl48_interleaved(s, io, frames);
    if (n == CL48_ERROR) {
        fputs("cl48: conversion failed\n", stderr);
        return -1;
    }
    size_t bytes = n * stride;
    swap_if_big_endian(data, bytes);
    while (bytes) {
        ssize_t sent = write(STDOUT_FILENO, data, bytes);
        if (sent < 0 && errno == EINTR) continue;
        if (sent <= 0) {
            if (!sent) errno = EIO;
            perror("cl48: write");
            return -1;
        }
        data += sent;
        bytes -= (size_t)sent;
    }
    *out += n;
    return 0;
}

static int stream(cl48 *s, float *io, size_t block, size_t stride, int tail, int stats)
{
    uint64_t in = 0, out = 0;
    unsigned char *data = (unsigned char *)io;
    size_t carry = 0;
    for (;;) {
        ssize_t got = read(STDIN_FILENO, data + carry, block * stride - carry);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) {
            perror("cl48: read");
            return 1;
        }
        if (!got) break;
        size_t bytes = carry + (size_t)got;
        size_t frames = bytes / stride;
        carry = bytes % stride;
        if (!frames) continue;
        if (convert(s, io, frames, stride, &out)) return 1;
        in += frames;
        /* Output occupies at most the complete input frames. The next
           frame's partial bytes remain intact after the in-place call. */
        if (carry) memmove(data, data + frames * stride, carry);
    }
    if (carry) {
        fprintf(stderr, "cl48: truncated input frame (%zu of %zu bytes)\n", carry, stride);
        return 1;
    }
    size_t padding = tail && in ? cl48_taps(s) - 1u : 0;
    for (size_t left = padding; left;) {
        size_t frames = left < block ? left : block;
        memset(io, 0, frames * stride);
        if (convert(s, io, frames, stride, &out)) return 1;
        left -= frames;
    }
    if (stats) {
        cl48_stats counts = cl48_counters(s);
        fprintf(stderr, "input_frames=%" PRIu64 " padding_frames=%zu output_frames=%" PRIu64
                " taps=%u backend=%s state_bytes=%zu dispatched=%" PRIu64
                " completed=%" PRIu64 " recomputed=%" PRIu64 " busy=%" PRIu64 "\n",
                in, padding, out, cl48_taps(s), cl48_backend(s), cl48_bytes(s),
                counts.dispatched, counts.completed, counts.recomputed, counts.busy);
    }
    return 0;
}

int main(int argc, char **argv)
{
    unsigned channels = 2, threads = 1, block = 128, flags = 0;
    cl48_quality quality = CL48_HIFI;
    int tail = 0, stats = 0;
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "--help") || !strcmp(arg, "-h")) {
            usage(stdout);
            return 0;
        } else if (!strcmp(arg, "--spin")) flags |= CL48_SPIN;
        else if (!strcmp(arg, "--tail")) tail = 1;
        else if (!strcmp(arg, "--stats")) stats = 1;
        else {
            if (++i >= argc) goto invalid;
            const char *value = argv[i];
            if (!strcmp(arg, "-c")) channels = number(value, CL48_MAX_CHANNELS);
            else if (!strcmp(arg, "-t")) threads = number(value, CL48_MAX_THREADS);
            else if (!strcmp(arg, "-b")) block = number(value, 65536);
            else if (!strcmp(arg, "-q")) {
                if (!strcmp(value, "fast")) quality = CL48_FAST;
                else if (!strcmp(value, "hifi")) quality = CL48_HIFI;
                else if (!strcmp(value, "linear")) quality = CL48_LINEAR;
                else goto invalid;
            } else goto invalid;
            if (!channels || !threads || !block) goto invalid;
        }
    }
    signal(SIGPIPE, SIG_IGN);
    const size_t stride = channels * sizeof(float);
    float *io = malloc(block * stride);
    if (!io) {
        perror("cl48: buffer allocation");
        return 1;
    }
    cl48 *s = cl48_create(channels, threads, quality, flags);
    if (!s) {
        fputs("cl48: processor creation failed, check thread and channel counts\n", stderr);
        free(io);
        return 1;
    }
    int status = stream(s, io, block, stride, tail, stats);
    cl48_destroy(s);
    free(io);
    return status;

invalid:
    usage(stderr);
    return 2;
}
