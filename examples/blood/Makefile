DARWIN := $(wildcard /usr/bin/sw_vers)
FTLC ?= ftlc
ifneq ($(filter default undefined,$(origin CC)),)
CC := $(if $(DARWIN),clang,$(FTLC))
endif
CLEAN ?= ../../build/clean
HOST_CC ?= gcc
BBENCH ?= $(if $(wildcard build/upstream/bbench),build/upstream/bbench,bbench)
export CC FTLC HOST_CC CLEAN BBENCH

CFLAGS := -std=c17 -O3 $(if $(DARWIN),-D_DARWIN_C_SOURCE,-march=x86-64-v3) -Wall -Wextra -Werror
D := build/verified
PLATFORM := $(if $(DARWIN),,linux/)
LOOP := $(if $(DARWIN),tune,linux)/loop.c
VERIFY := $(PLATFORM)verify.sh
NATIVE := $(PLATFORM)cgrep.c short.h short_neon.h bytevec.h short_scalar.h $(PLATFORM)tree.h $(PLATFORM)index.h cjq.c query.c search.c policy.c
SIMD := short.clean ../../toolchain/simd/Simd.lean ../../toolchain/simd/Neon.lean
ifeq ($(DARWIN),)
SIMD += linux/CountExtra.lean linux/TreeExtra.lean linux/extra.clean
endif
FIVE_INPUTS := five.clean ../../toolchain/simd/Probes.lean five_neon.h
FILTERS := five/first.h five/pair.h five/endpoints.h adaptive/router.h
ifeq ($(ADAPTIVE_TRIAL),1)
SIMD += $(FIVE_INPUTS) $(if $(filter 1,$(COMPACT_TRIAL)),compact,adaptive).clean $(FILTERS) adaptive/adaptive.h
else ifeq ($(FIVE_TRIAL),1)
SIMD += $(FIVE_INPUTS)
else ifneq ($(DARWIN),)
ifneq ($(PRIOR_CLI),1)
# The measured Apple winner. verify.sh captures this header as adaptive.h.
SIMD += $(FIVE_INPUTS) compact.clean $(FILTERS) compact/first_reverse.h
ifeq ($(PACKED_TRIAL),1)
SIMD += layout.clean layout/PackedSource.lean layout/PackedImports.lean layout/PackedProof.lean layout/PackedAgent.lean layout/packed.h
endif
endif
endif
TOOLS := build/cgrep build/cjq

.PHONY: all verify corpus check rivals bench suite upstream challenge confirm report sanitize clean baseline independent compare replay \
        train tune replay-tune test-tune compare-tuned check-tree replay-tree target-tools compare-plain compare-indexed replay-target require-target diagnose-plain replay-direct \
        equivalence trace-predicates prove-access replay-native compare-groups replay-groups compare-walk replay-walk compare-steal replay-steal compare-stream replay-stream
all: $(TOOLS)
verify: $(D)/verified

build:
	mkdir -p $@

# Check content even for restored sources with old timestamps.
.PHONY: force-snapshot
$(D)/verified: force-snapshot $(CLEAN) project.clean $(SIMD) $(VERIFY) $(NATIVE) $(wildcard *.lean) | build
	sh $(VERIFY) --if-current $(filter-out force-snapshot,$^)

ifneq ($(DARWIN),)
# Build the same plan numbers, with native Apple Clang and no GCC profile data.
recipe = $(shell awk -v tool=$(1) '$$1 == tool {print substr($$2,1,1)"-o3"}' tune/defaults)
else
# Only PGO defaults require training inputs for an ordinary build.
ifneq ($(findstring -pgo,$(shell cat tune/defaults)),)
$(TOOLS): build/tune-loop tune/workloads.h tune/generate.c tune/inputs.sha256 | train
endif
recipe = $(shell awk -v tool=$(1) '$$1 == tool {print $$2}' tune/defaults)

endif

$(TOOLS): $(D)/verified tune/defaults tune/build.sh
	sh tune/build.sh $(@F) $(call recipe,$(@F)) $@

build/tune-loop: $(LOOP) tune/workloads.h lab/command.h $(D)/verified | build
	$(HOST_CC) $(CFLAGS) -I$(D) $< -lm -o $@

build/tune-replay: $(LOOP) tune/workloads.h lab/command.h policy.c | build
	$(HOST_CC) $(CFLAGS) -DREPLAY $< -lm -o $@

build/tune-data: tune/generate.c | build
	$(HOST_CC) $(CFLAGS) $< -o $@

train: build/tune-data corpus
	sh tune/data.sh train
	sh tune/data.sh review

tune: check train build/tune-loop
	sh tune/sweep.sh

check-tree: check build/tune-loop
	sh compiler.sh
	sh tune/check-tree.sh

replay-tree: build/tune-replay build/measure
	sh lab/replay-tree.sh lab/trees/workers lab/trees/aligned

# Preserve the original no-index protocol and measure warm queries separately.
target-tools: check independent rivals build/measure
	@test -x build/upstream/bgrep && test -x build/upstream/bjq || { echo "Run make upstream first"; exit 2; }
	sh compiler.sh

compare-plain: target-tools $(if $(COMPARE_BEFORE),,baseline)
	sh lab/plain.sh

.PHONY: replay-apple replay-adaptive replay-compact replay-layout reproduce-compact five-candidate adaptive-candidate compact-candidate
five-candidate: $(CLEAN)
	sh five/stage.sh

compact-candidate: $(CLEAN) | build
	python3 compact/review.py build $(if $(COMPACT_RUN),--kernel "$(COMPACT_RUN)")

adaptive-candidate: $(CLEAN) | build
	python3 compact/review.py build --previous $(if $(ADAPTIVE_RUN),--kernel "$(ADAPTIVE_RUN)")

replay-adaptive: build/measure
	cd adaptive/results/apple && sha256sum --quiet --strict -c manifest.sha256
	python3 compact/review.py replay --previous
	cd lab/apple/adaptive && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/adaptive/plain
	python3 lab/apple/report.py --adaptive

# Exact reproduction additionally requires the archived Apple toolchain.
reproduce-compact: build/cgrep replay-compact
	python3 compact/test_review.py --installed

replay-compact: build/measure
	cd compact/results/apple && sha256sum --quiet --strict -c manifest.sha256
	python3 compact/test_review.py
	python3 compact/review.py replay
	@echo "First Blood run (wrapper error after recording)"
	cd lab/apple/compact/initial && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/compact/initial/plain
	python3 lab/apple/report.py --compact-initial
	@echo "Completed Blood rerun"
	cd lab/apple/compact && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/compact/plain
	python3 lab/apple/report.py --compact

replay-layout: build/measure
	cd layout/results/apple && sha256sum --quiet --strict -c manifest.sha256
	python3 layout/test_guard.py
	python3 layout/diagnose.py --report layout/results/apple/layout.json
	python3 layout/review.py replay
	cd lab/apple/layout && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/layout/plain
	python3 lab/apple/report.py --layout

.PHONY: replay-workers reproduce-workers
replay-workers: build/measure build/tune-replay
	cd lab/apple/workers/results && sha256sum --quiet --strict -c manifest.sha256
	python3 lab/apple/workers/test_replay.py
	python3 lab/apple/workers/replay.py
	sh lab/threshold.sh lab/apple/workers/results/plain
	python3 lab/apple/report.py --workers
	sh lab/threshold.sh lab/apple/workers/results/main-port/plain
	python3 lab/apple/report.py --workers-main

# Exact reproduction needs Apple Clang and the Apple production build.
reproduce-workers: build/cgrep replay-workers
	python3 lab/apple/workers/reproduce.py

.PHONY: replay-apple-stream reproduce-stream
replay-apple-stream: build/measure build/tune-replay
	cd lab/apple/stream/results && sha256sum --quiet --strict -c manifest.sha256
	python3 lab/apple/stream/test_review.py
	python3 lab/apple/stream/review.py
	sh lab/threshold.sh lab/apple/stream/results/plain
	python3 lab/apple/report.py --stream
	sh lab/threshold.sh lab/apple/stream/results/main-port/plain
	python3 lab/apple/report.py --stream-main

reproduce-stream: build/cgrep replay-apple-stream
	python3 lab/apple/stream/pilot.py
	python3 lab/apple/stream/trial.py reproduce

.PHONY: replay-overlap reproduce-overlap m4 check-m4
replay-overlap: build/measure build/tune-replay
	cd lab/apple/overlap/results && sha256sum --quiet --strict -c manifest.sha256
	python3 lab/apple/overlap/test_evidence.py
	python3 lab/apple/overlap/evidence.py
	sh lab/threshold.sh lab/apple/overlap/results/plain
	python3 lab/apple/report.py --overlap
	sh lab/threshold.sh lab/apple/overlap/results/main-port/plain
	python3 lab/apple/report.py --overlap-main

reproduce-overlap: build/cgrep replay-overlap
	python3 lab/apple/overlap/race.py reproduce

# Keep the target-specific verified CLI alongside the generic Apple control.
m4: | build
	python3 lab/apple/overlap/release.py

check-m4: build/cgrep build/tune-replay
	python3 lab/apple/overlap/release.py --check
	python3 lab/apple/overlap/test_install.py

.PHONY: prove-handoff replay-handoff reproduce-handoff
prove-handoff:
	$(MAKE) -C ../.. handoff-check
	python3 lab/apple/handoff/gate.py

replay-handoff: build/measure build/tune-replay
	cd lab/apple/handoff/results && sha256sum --quiet --strict -c manifest.sha256
	python3 lab/apple/handoff/test_record.py
	python3 lab/apple/handoff/record.py
	python3 lab/apple/handoff/profile.py
	sh lab/threshold.sh lab/apple/handoff/results/plain
	python3 lab/apple/report.py --handoff
	sh lab/threshold.sh lab/apple/handoff/results/main-port/plain
	python3 lab/apple/report.py --handoff-main

reproduce-handoff: build/cgrep replay-handoff
	python3 lab/apple/handoff/contest.py reproduce

QUERIES := lab/apple/queries
.PHONY: prove-queries replay-queries m4-queries check-m4-queries
prove-queries: | build
	$(MAKE) -C ../.. build/clean
	python3 -B $(QUERIES)/mutations.py
	python3 -B $(QUERIES)/admission.py

replay-queries: build/measure
	python3 -B $(QUERIES)/query_evidence.py replay
	python3 -B $(QUERIES)/test_review.py
	python3 -B $(QUERIES)/table.py | cmp - $(QUERIES)/RESULTS.md

m4-queries: all build/measure build/tune-replay
	@test -L build/m4 || $(MAKE) m4
	python3 -B $(QUERIES)/install.py

check-m4-queries: build/measure build/tune-replay
	python3 -B $(QUERIES)/install.py --check

replay-apple: build/measure replay-adaptive replay-compact replay-layout replay-workers replay-apple-stream replay-overlap replay-handoff
	sh lab/threshold.sh lab/apple/plain
	cd lab/apple && sha256sum --quiet -c manifest.sha256
	python3 lab/apple/report.py
	cd lab/apple/fused && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/fused/plain
	build/measure --report <lab/apple/fused/change/samples.csv
	python3 lab/apple/report.py --fused
	cd five/results/apple && sha256sum --quiet --strict -c manifest.sha256
	python3 five/test_confirm.py
	python3 five/confirm.py --report five/results/apple
	cd lab/apple/five && sha256sum --quiet --strict -c manifest.sha256
	sh lab/threshold.sh lab/apple/five/plain
	python3 lab/apple/report.py --five

build/counts build/read build/controls build/groups: build/%: lab/%.c lab/command.h | build
	$(HOST_CC) $(CFLAGS) $< -o $@

compare-walk: compare-plain
	sh lab/walk.sh

replay-walk: build/measure build/tune-replay
	awk '{n[$$2]++} END {split("cpu.csv pairs.csv binaries.sha256 mixed.csv plan-before.csv plan-after.csv",f); \
	     for (i in f) if (n[f[i]]!=1) exit 1}' lab/walk/manifest.sha256
	sh lab/threshold.sh lab/walk
	sh lab/replay-tree.sh lab/walk
	build/measure --report-mixed <lab/walk/mixed.csv

compare-steal: target-tools
	@test -n "$(COMPARE_BEFORE)" || { echo "Set COMPARE_BEFORE to the previous build directory"; exit 2; }
	sh lab/plain.sh
	sh lab/walk.sh --skew
	sh tune/check-tree.sh
	sh tune/check-tree.sh cgrep
	sh lab/handoffs.sh

replay-steal: build/measure build/tune-replay
	sh lab/replay-steal.sh

compare-stream: target-tools build/tune-loop build/counts build/read build/controls
	sh lab/stream.sh

.PHONY: replay-linux-stream
replay-stream: $(if $(DARWIN),replay-apple-stream,replay-linux-stream)

build/linux-replay: linux/loop.c tune/workloads.h lab/command.h policy.c | build
	$(HOST_CC) $(CFLAGS) -DREPLAY $< -lm -o $@

replay-linux-stream: build/measure build/linux-replay
	STREAM_REPLAY=build/linux-replay sh lab/replay-stream.sh lab/stream

compare-groups: target-tools build/groups
	sh lab/groups.sh

replay-groups: build/measure build/tune-replay
	sh lab/replay-groups.sh

diagnose-plain: target-tools build/counts build/read build/controls
	sh lab/diagnose.sh

equivalence: all build/tune-loop train
	sh lab/equivalence.sh

trace-predicates: all independent corpus build/measure
	sh compiler.sh
	sh lab/trace.sh

prove-access: $(CLEAN) independent corpus
	sh lab/access.sh

replay-native: build/measure build/tune-replay
	sh lab/replay-tree.sh lab/native
	sh lab/replay-native.sh lab/direct lab/native/previous
	sh lab/replay-native.sh lab/native lab/native
	LC_ALL=C awk -f lab/diagnose.awk lab/native/read.csv lab/native/counts.csv lab/native/controls.csv

replay-direct: build/measure build/tune-replay
	sh lab/threshold.sh lab/direct
	build/tune-replay report tree holdout <lab/direct/pairs.csv
	LC_ALL=C awk -f lab/diagnose.awk lab/direct/read.csv lab/direct/counts.csv lab/direct/controls.csv

compare-indexed: target-tools
	sh lab/index.sh
	sh lab/threshold.sh build/indexed

replay-target: build/measure build/tune-replay
	sh lab/threshold.sh lab/target/plain
	build/tune-replay report tree holdout <lab/target/plain/pairs.csv
	sh lab/threshold.sh lab/target/indexed

require-target: build/measure
	sh lab/threshold.sh $(or $(RESULTS),build/indexed) --require

compare-tuned: independent corpus rivals build/measure
	@test -x build/upstream/bgrep && test -x build/upstream/bjq || { echo "Run make upstream first"; exit 2; }
	sh compiler.sh
	sh tune/evaluate.sh

replay-tune: build/tune-replay build/measure
	sh tune/replay.sh tune/results/initial
	sh tune/replay.sh tune/results/latest
	cd tune/results && sha256sum -c --quiet manifest.sha256
	build/measure --report <tune/results/evaluation.csv
	LC_ALL=C awk -f lab/summary.awk tune/results/evaluation.csv

test-tune: replay-tune train build/tune-loop
	sh tune/test.sh

build/generate: corpus.c | build
	$(HOST_CC) $(CFLAGS) $< -o $@

corpus: build/generate
	sh corpus.sh

build/test-walk: linux/test-walk.c linux/tree.h | build
	$(HOST_CC) $(CFLAGS) $< -pthread -o $@

check: all corpus $(if $(DARWIN),,build/test-walk)
ifeq ($(DARWIN),)
	./build/test-walk
endif
	sh $(PLATFORM)test-grep.sh ./build/cgrep
	sh test-jq.sh ./build/cjq
	sh $(PLATFORM)test-tree.sh ./build/cgrep
ifeq ($(DARWIN),)
	sh test-index.sh ./build/cgrep
else
	@echo "Linux inotify index tests excluded on macOS"
endif

rivals: | build
	sh rivals.sh

bench: check rivals
	sh bench.sh

suite: check rivals
	sh compiler.sh
	sh bench.sh --source

upstream: | build
	sh compiler.sh --build

challenge: upstream
	$(MAKE) suite RIVALS=source BBENCH=build/upstream/bbench

confirm: check rivals
	sh bench.sh --confirm

report:
	sha256sum -c --quiet results/manifest.sha256
	sh report.sh results/source results/confirm results/release

# Independent, paired end-to-end benchmark against the previous commit.
baseline: verify $(if $(DARWIN),build/cjq)
ifneq ($(DARWIN),)
	python3 lab/apple/baseline.py
	$(HOST_CC) $(CFLAGS) -I$(D) -I$(D)/source build/before/g3.c -pthread -o build/before/cgrep
	cp build/cjq build/before/cjq
else
	sh lab/baseline.sh
	$(HOST_CC) $(CFLAGS) -I$(D) build/before/cgrep.c -pthread -o build/before/cgrep
	$(HOST_CC) $(CFLAGS) -I$(D) build/before/cjq.c -o build/before/cjq
endif

build/inputs: lab/inputs.c | build
	$(HOST_CC) $(CFLAGS) $< -o $@

independent: build/inputs
	sh lab/inputs.sh

build/measure: lab/measure.c lab/command.h | build
	$(HOST_CC) $(CFLAGS) $< -o $@

compare: check independent $(if $(COMPARE_BEFORE),,baseline) rivals build/measure
	@test -x build/upstream/bgrep && test -x build/upstream/bjq || { echo "Run make upstream first"; exit 2; }
	sh compiler.sh
	sh lab/run.sh
	LC_ALL=C awk -f lab/summary.awk build/measurements/samples.csv

replay: build/measure
	sha256sum -c --quiet lab/results/manifest.sha256
	build/measure --report <lab/results/samples.csv
	LC_ALL=C awk -f lab/summary.awk lab/results/samples.csv
	LC_ALL=C awk -v diagnostic=1 -f lab/summary.awk lab/results/planner.csv

sanitize: verify corpus
	sh tune/build.sh cgrep $(firstword $(subst -, ,$(call recipe,cgrep)))-san build/cgrep-san
	sh tune/build.sh cjq $(firstword $(subst -, ,$(call recipe,cjq)))-san build/cjq-san
	sh $(PLATFORM)test-grep.sh ./build/cgrep-san
	sh test-jq.sh ./build/cjq-san
	sh $(PLATFORM)test-tree.sh ./build/cgrep-san
ifeq ($(DARWIN),)
	sh test-index.sh ./build/cgrep-san
else
	@echo "Linux inotify index tests excluded on macOS"
endif

clean:
	rm -rf build
