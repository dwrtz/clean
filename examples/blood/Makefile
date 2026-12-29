FTLC ?= ftlc
ifneq ($(filter default undefined,$(origin CC)),)
CC := $(FTLC)
endif
CLEAN ?= ../../build/clean
HOST_CC ?= gcc
BBENCH ?= $(if $(wildcard build/upstream/bbench),build/upstream/bbench,bbench)
export CC FTLC HOST_CC CLEAN BBENCH

CFLAGS := -std=c17 -O3 -march=x86-64-v3 -Wall -Wextra -Werror
D := build/verified
NATIVE := cgrep.c tree.h index.h cjq.c query.c search.c policy.c
TOOLS := build/cgrep build/cjq

.PHONY: all verify corpus check rivals bench suite upstream challenge confirm report sanitize clean baseline independent compare replay \
        train tune replay-tune test-tune compare-tuned check-tree replay-tree target-tools compare-plain compare-indexed replay-target require-target diagnose-plain replay-direct \
        equivalence trace-predicates prove-access replay-native compare-groups replay-groups compare-walk replay-walk compare-steal replay-steal compare-stream replay-stream
all: $(TOOLS)
verify: $(D)/verified

build:
	mkdir -p $@

$(D)/verified: $(CLEAN) project.clean verify.sh $(NATIVE) $(wildcard *.lean) | build
	sh verify.sh

# Only PGO defaults require training inputs for an ordinary build.
ifneq ($(findstring -pgo,$(shell cat tune/defaults)),)
$(TOOLS): build/tune-loop tune/workloads.h tune/generate.c tune/inputs.sha256 | train
endif
recipe = $(shell awk -v tool=$(1) '$$1 == tool {print $$2}' tune/defaults)

$(TOOLS): $(D)/verified tune/defaults tune/build.sh
	sh tune/build.sh $(@F) $(call recipe,$(@F)) $@

build/tune-loop: tune/loop.c tune/workloads.h lab/command.h $(D)/verified | build
	$(HOST_CC) $(CFLAGS) -I$(D) $< -lm -o $@

build/tune-replay: tune/loop.c tune/workloads.h lab/command.h policy.c | build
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

replay-stream: build/measure build/tune-replay
	sh lab/replay-stream.sh lab/stream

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

build/test-walk: test-walk.c tree.h | build
	$(HOST_CC) $(CFLAGS) $< -pthread -o $@

check: all corpus build/test-walk
	./build/test-walk
	sh test-grep.sh ./build/cgrep
	sh test-jq.sh ./build/cjq
	sh test-tree.sh ./build/cgrep
	sh test-index.sh ./build/cgrep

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
baseline: verify
	sh lab/baseline.sh
	$(HOST_CC) $(CFLAGS) -I$(D) build/before/cgrep.c -pthread -o build/before/cgrep
	$(HOST_CC) $(CFLAGS) -I$(D) build/before/cjq.c -o build/before/cjq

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
	sh test-grep.sh ./build/cgrep-san
	sh test-jq.sh ./build/cjq-san
	sh test-tree.sh ./build/cgrep-san
	sh test-index.sh ./build/cgrep-san

clean:
	rm -rf build
