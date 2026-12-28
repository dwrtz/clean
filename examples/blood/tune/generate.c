/* Reproducible synthetic workloads. Invoke inside the target directory.
   The holdout changes schemas, domains, lengths and selectivity, not just seeds.
   Draws occupy separate statements so C argument evaluation order is immaterial. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t state;

static unsigned draw(unsigned limit) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state % limit;
}
#define PICK(values) ((values)[draw(sizeof(values) / sizeof *(values))])

static FILE *start(const char *path, uint32_t seed) {
    state = seed;
    FILE *file = fopen(path, "wb");
    if (!file) { perror(path); exit(1); }
    return file;
}

static void finish(FILE *file) {
    int failed = ferror(file);
    if (fclose(file) || failed) { fputs("could not write dataset\n", stderr); exit(1); }
}

static void train_logs(void) {
    const char *routes[] = {"/feed", "/images/preview", "/billing/invoices", "/shop/basket"};
    const char *jobs[] = {"index", "mail", "invoice", "resize", "daily-summary"};
    FILE *f = start("gateway.log", 0xb8b0a311);
    for (unsigned i = 0; i < 137000; ++i) {
        unsigned service = draw(20);
        const char *route = PICK(routes);
        unsigned bytes = draw(1000000);
        unsigned ms = 350 + draw(650);
        /* Some requests include two timings or a cache hit without a duration. */
        unsigned kind = draw(20);
        fprintf(f, "req=%08u upstream=svc-%02u GET %s size=%u result=200 ", i, service, route, bytes);
        if (!kind) fputs("cache=hit\n", f);
        else fprintf(f, "%sms=%u\n", kind < 3 ? "ms=812 retry " : "", ms);
    }
    finish(f);

    f = start("queue.log", 0xbe287e42);
    for (unsigned i = 0; i < 147000; ++i) {
        unsigned q = draw(64);
        const char *job = PICK(jobs);
        unsigned id = draw(50000);
        unsigned attempt = draw(100);
        unsigned wait = draw(1500);
        fprintf(f, "queue-%02u task=%s sequence=%u tenant=%u worker=%u status=%s wait=%u\n",
                q, job, i, id, i % 36, attempt < 6 ? "RETRY" : "ACCEPTED", wait);
    }
    finish(f);
}

static void train_records(void) {
    const char *depots[] = {"Portland", "Boise", "San Francisco", "El Paso"};
    const char *modes[] = {"express", "pickup", "overnight", "standard"};
    FILE *f = start("orders.json", 0x497be1a1);
    fputc('[', f);
    for (unsigned i = 0; i < 109000; ++i) {
        const char *city = PICK(depots);
        const char *mode = PICK(modes);
        unsigned items = 1 + draw(15);
        unsigned cents = items * (99 + draw(90000));
        unsigned packed = draw(3);
        if (i) fputc(',', f);
        fprintf(f, "{\"order\":%u,\"depot\":\"%s\",\"delivery\":\"%s\",\"items\":%u,"
                   "\"total_cents\":%u,\"packed\":%s,\"refund\":null}",
                7000000+i, city, mode, items, cents, packed ? "true" : "false");
    }
    fputs("]\n", f);
    finish(f);

    f = start("readings.ndjson", 0xd81762cf);
    for (unsigned i = 0; i < 126000; ++i) {
        unsigned site = draw(600);
        unsigned temp = draw(760);
        unsigned flow = draw(2000);
        const char *space = draw(16) ? "" : " ";
        fprintf(f, "{\"station\":\"plant-%03u\",\"time\":1760%09u,%s\"temp\":%s%u,"
                   "\"flow_lpm\":%u,\"calibrated\":%s}\n",
                site, i*250, space, space, temp, flow, site % 20 ? "true" : "false");
    }
    finish(f);
}

static void holdout_logs(void) {
    const char *paths[] = {"public", "api/v3/catalog", "store/items", "download/monthly/summary"};
    FILE *f = start("edge.log", 0x8c7ad1b5);
    for (unsigned i = 0; i < 130000; ++i) {
        unsigned zone = draw(500);
        unsigned service = draw(100);
        const char *path = PICK(paths);
        unsigned denied = draw(13);
        unsigned ms = draw(100) < 3 ? 800 + draw(200) : draw(340);
        /* Pre-service timings are decoys. Failed authorization has no upstream. */
        fprintf(f, "edge=%u trace=%08x request=/%s/%u %s", zone, i, path, i,
                i % 9 ? "" : "auth_ms=923 ");
        if (denied) fprintf(f, "target=svc-%02u ALLOW total_ms=%u\n", service, ms);
        else fputs("DENIED rule=missing-token\n", f);
    }
    finish(f);

    f = start("render.log", 0x136ca4fc);
    for (unsigned i = 0; i < 141000; ++i) {
        unsigned workers = 1 + draw(24);
        unsigned samples = 200 + draw(800);
        unsigned done = draw(10);
        fprintf(f, "render frame=%06u tile-%03u workers=%u source=layer-%02u samples=%u phase=%s\n",
                i/256, i%256, workers, i%31, samples, done < 8 ? "COMPLETE" : "IN_PROGRESS");
    }
    finish(f);
}

static void holdout_records(void) {
    const char *airports[] = {"DXB", "PDX", "BLR", "ORD", "SFO", "SEA", "MAD", "YYZ"};
    const char *assets[] = {"archive", "warehouse/export", "projects/active/notes",
                            "reports/quarterly/operations/summary"};
    FILE *f = start("flights.json", 0x15421bc9);
    fputc('[', f);
    for (unsigned i = 0; i < 97000; ++i) {
        unsigned from = draw(8);
        unsigned to = (from + 1 + draw(7)) % 8;
        unsigned gate = 1 + draw(119);
        unsigned delay = draw(10) ? draw(38) : draw(280);
        const char *space = draw(6) ? "" : " ";
        if (i) fputs(i % 100 ? "," : ",\n", f);
        fprintf(f, "{\"origin\":\"%s\",%s\"destination\":%s\"%s\",\"flight\":\"ZX%u\","
                   "\"gate\":%u,\"delay\":%u,\"cancelled\":false,\"scheduled\":%u}",
                airports[from], space, space, airports[to], i+91, gate, delay, 1800000000+i*60);
    }
    fputs("]\n", f);
    finish(f);

    f = start("audit.ndjson", 0xf072dc80);
    for (unsigned i = 0; i < 94000; ++i) {
        unsigned actor = draw(20000);
        const char *asset = PICK(assets);
        unsigned risk = draw(101);
        const char *action = draw(5) ? "view" : "edit";
        fprintf(f, "{\"event_sequence\":842000%09u,\"actor\":\"team-%u\",\"operation\":\"%s\","
                   "\"asset\":\"/%s/%u\",\"risk\":%u,\"review\":%s}\n",
                i, actor, action, asset, i%3500, risk, risk < 80 ? "null" : "true");
    }
    finish(f);
}

/* Second-generation JSON evaluation only. Neither schema is used by
   the profile, screening or ranking steps. */
static void validation_records(void) {
    const char *shows[] = {"After Hours", "Paths", "Science on the Move", "Four Corners",
                           "The Architecture of Everyday Things", "Out Here"};
    const char *langs[] = {"en", "es", "fr", "pt-BR", "de", "ja"};
    const char *captions[] = {"true", "true", "false", "null"};
    FILE *f = start("catalog.json", 0x6f2d379b);
    fputc('[', f);
    for (unsigned i = 0; i < 106000; ++i) {
        const char *show = PICK(shows);
        const char *lang = PICK(langs);
        const char *available = PICK(captions);
        unsigned season = 1 + draw(23);
        unsigned duration = draw(5) ? 75 + draw(3420) : 3500 + draw(4200);
        const char *space = draw(9) ? "" : " ";
        if (i) fputc(',', f);
        fprintf(f, "{\"episode\":\"R%u\",\"show\":\"%s\",\"duration\":%u,"
                   "%s\"season\":%s%u,\"captions\":%s,\"language\":\"%s\"}",
                11200+i, show, duration, space, space, season, available, lang);
    }
    fputs("]\n", f);
    finish(f);

    const char *regions[] = {"east", "hill-park", "north-terminal", "west", "city-center"};
    const char *modes[] = {"charge", "import", "export", "standby", "battery-discharge"};
    f = start("grid.ndjson", 0xe25c1aa8);
    for (unsigned i = 0; i < 119000; ++i) {
        const char *region = PICK(regions);
        const char *mode = PICK(modes);
        unsigned watts = !strcmp(mode, "standby") ? draw(90) : draw(7801);
        unsigned phase = 1 + draw(3);
        const char *space = draw(24) ? "" : "\t";
        fprintf(f, "{\"bucket\":1790%09u,\"site\":\"%s-%u\",%s\"watts\":%s%u,"
                   "\"mode\":\"%s\",\"phase\":%u,\"online\":%s}\n",
                (i/64)*300000, region, i%64, space, space, watts, mode, phase,
                watts ? "true" : "false");
    }
    finish(f);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "train")) {
        train_logs();
        train_records();
    } else if (argc == 2 && !strcmp(argv[1], "holdout")) {
        holdout_logs();
        holdout_records();
    } else if (argc == 2 && !strcmp(argv[1], "review")) {
        holdout_records();
    } else if (argc == 2 && !strcmp(argv[1], "validation")) {
        validation_records();
    } else {
        fputs("usage: generate train|holdout|review|validation\n", stderr);
        return 2;
    }
    return 0;
}
