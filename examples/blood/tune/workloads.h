/* Paths relative to build/. Each phase gets exactly four tasks per tool. */
static const struct workload tasks[2][2][4] = {
    {
        {
            {"published-log", GREP, {"-j1", SERVICE, "corpus/log50m.txt"}},
            {"busy-gateway", GREP, {"-j1", "-c", SERVICE, "train/gateway.log"}},
            {"queue-retry", GREP, {"-j1", "-c", "RETRY", "train/queue.log"}},
            {"queue-delay", GREP, {"-j1", "-c", "queue-[0-9]{2}.*wait=[0-9]{3}", "train/queue.log"}}
        },
        {
            {"published-array", JQ, {"-r", ".[] | select(.status >= 500) | .id", "corpus/array15m.json"}},
            {"orders", JQ, {"-c", ".[] | select(.items >= 8) | {order, depot, items}", "train/orders.json"}},
            {"stations", JQ, {"-r", ".station", "train/readings.ndjson"}},
            {"temperature", JQ, {"-c", "select(.temp >= 700) | {station, temp, time}", "train/readings.ndjson"}}
        }
    },
    {
        {
            {"rare-edge", GREP, {"-j1", SERVICE, "holdout/edge.log"}},
            {"edge-denied", GREP, {"-j1", "-c", "DENIED", "holdout/edge.log"}},
            {"render-tile", GREP, {"-j1", "-c", "tile-[0-9]{3}.*COMPLETE", "holdout/render.log"}},
            {"render-done", GREP, {"-j1", "-c", "COMPLETE", "holdout/render.log"}}
        },
        {
            {"flights", JQ, {"-r", ".[] | select(.delay >= 90) | .flight", "holdout/flights.json"}},
            {"airport", JQ, {"-c", ".[] | {origin, destination, gate}", "holdout/flights.json"}},
            {"asset", JQ, {"-r", ".asset", "holdout/audit.ndjson"}},
            {"risk", JQ, {"-c", "select(.risk >= 55) | {asset, actor, risk}", "holdout/audit.ndjson"}}
        }
    }
};

/* In the second search, two difficult first-generation JSON tasks
   become training data. Both validation schemas are new. */
static const struct workload refined[2][4] = {
    {
        {"published-array", JQ, {"-r", ".[] | select(.status >= 500) | .id", "corpus/array15m.json"}},
        {"stations", JQ, {"-r", ".station", "train/readings.ndjson"}},
        {"airport", JQ, {"-c", ".[] | {origin, destination, gate}", "review/flights.json"}},
        {"risk", JQ, {"-c", "select(.risk >= 55) | {asset, actor, risk}", "review/audit.ndjson"}}
    },
    {
        {"long-form", JQ, {"-r", ".[] | select(.duration >= 3600) | .episode", "validation/catalog.json"}},
        {"series", JQ, {"-c", ".[] | {show, season, captions}", "validation/catalog.json"}},
        {"grid-mode", JQ, {"-r", ".mode", "validation/grid.ndjson"}},
        {"peak-load", JQ, {"-c", "select(.watts >= 4200) | {site, bucket, watts}", "validation/grid.ndjson"}}
    }
};
