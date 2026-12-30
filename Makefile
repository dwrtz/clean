include compiler.mk
LEAN ?= lean
export LEAN
NATIVE := toolchain/driver.c toolchain/bootstrap.c toolchain/frontend.c toolchain/loops.c toolchain/proc.c \
          toolchain/checked.c toolchain/project.c toolchain/bind.c toolchain/machine.c
PROOFS := $(wildcard toolchain/verify/*.lean) $(wildcard toolchain/*.lean) $(wildcard toolchain/*.clean)

.PHONY: all bootstrap demo audio-demo integrity proof verify check replay audio-proof ftlc-test \
        native-check mutations frontend-test self-host-test self-test arena-test parser-test loops-test project-test proc-test machine-test check-isolated
all: build/clean

ifneq ($(wildcard /usr/bin/sw_vers),)
SEED_FLAGS := -D_DARWIN_C_SOURCE
endif
build/seed: $(NATIVE) $(wildcard toolchain/*.h) Makefile compiler.mk build/.compiler
	$(CC) $(SEED_FLAGS) -std=c17 -O2 -g0 -Wall -Wextra -Werror $(NATIVE) -o $@
	$(CC) -std=c17 -Wall -Wextra -Werror -include toolchain/checked.h -fsyntax-only toolchain/checked.c

# This source-only project imports no installed compiler modules.
.PHONY: short-check five-check adaptive-check compact-check layout-check workers-check stream-check claim-check handoff-check
short-check: build/seed
	CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" sh toolchain/tests/oblige.sh "$(CURDIR)/build/seed"
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh short/check.sh

five-check: build/seed
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh five/check.sh

compact-check: build/seed
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh compact/check.sh

layout-check: build/seed
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh layout/check.sh

workers-check: build/seed
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh lab/apple/workers/check.sh

stream-check: build/clean
	cd examples/blood && CLEAN="$(CURDIR)/build/clean" sh lab/apple/stream/check.sh

claim-check: build/clean
	cd examples/blood && CLEAN="$(CURDIR)/build/clean" sh lab/apple/overlap/check.sh

handoff-check: build/clean
	cd examples/blood && CLEAN="$(CURDIR)/build/clean" sh lab/apple/handoff/check.sh

adaptive-check: build/seed
	cd examples/blood && CLEAN_VERIFY_DIR="$(CURDIR)/toolchain/verify" CLEAN="$(CURDIR)/build/seed" sh adaptive/check.sh

ifneq ($(wildcard /usr/bin/sw_vers),)
build/clean: build/seed $(PROOFS) toolchain/darwin.sh
	sh toolchain/darwin.sh
else
build/clean: build/seed $(PROOFS)
	./build/seed bootstrap
endif

bootstrap: build/seed
	./build/seed bootstrap

demo: build/clean-delayed
	./build/clean-delayed

build/clean-delayed: examples/map/examples/delayed.c examples/map/runtime/delayed_map.c $(wildcard examples/map/include/*.h) build/.compiler
	$(CC) -Iexamples/map/include -std=c17 -O3 -pthread -Wall -Wextra -Werror $(filter %.c,$^) -o $@

audio-demo:
	$(MAKE) -C examples/audio build/dual_clock
	./examples/audio/build/dual_clock --quick

integrity:
	cd examples/map && sha256sum --check --quiet SHA256SUMS
	$(MAKE) -C examples/audio integrity

proof: verify

verify: build/clean
	sh examples/map/tests/verify.sh ./build/clean

replay: build/clean
	sh examples/map/tests/verify.sh ./build/clean --exact

audio-proof: build/clean
	@set -e; t=$$(mktemp -d build/audio.XXXXXXXX); \
	    trap 'rm -rf "$$t"' EXIT; \
	    ./build/clean verify examples/audio/project.clean "$$t/proofs"; \
	    cmp examples/audio/src/transfers.h "$$t/proofs/transfers/input.c"; \
	    $(MAKE) -C examples/audio compare-transfers PROOF="$(CURDIR)/$$t/proofs/transfers"

native-check:
	$(MAKE) -C examples/audio native-check

frontend-test: build/clean
	sh toolchain/tests/frontend.sh

mutations: build/clean
	sh examples/audio/tests/proof-mutations.sh

check: self-host-test self-test integrity demo verify audio-proof frontend-test loops-test project-test proc-test machine-test native-check mutations

# Darwin installs the seed and fresh Lean modules. It has neither the
# Linux bootstrap artifacts (including Scalar.olean) nor ELF executables.
.PHONY: check-apple model-test
check-apple: model-test integrity demo verify audio-proof frontend-test loops-test project-test proc-test native-check mutations short-check five-check adaptive-check compact-check layout-check workers-check stream-check claim-check handoff-check
	sh toolchain/tests/driver-bounds.sh
	sh toolchain/tests/decisions.sh
	@echo "Apple source and native tests passed. Linux self-host and ELF checks excluded."

loops-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/LoopCases.lean
	sh toolchain/tests/loops.sh
	sh toolchain/tests/loop-reject.sh
	sh toolchain/tests/numeric.sh

project-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/ChannelCases.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/ReleaseAcquire.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/RegionCases.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/BorrowCases.lean
	sh examples/channel/tests.sh ./build/clean
	sh toolchain/tests/bind.sh
	sh toolchain/tests/project.sh
	sh toolchain/tests/project-host.sh
	sh toolchain/tests/oblige.sh
	sh toolchain/tests/flow.sh

proc-test: build/clean
	sh toolchain/tests/proc.sh
	sh toolchain/tests/proc-reject.sh

machine-test: build/clean
	sh toolchain/tests/machine.sh
	sh toolchain/tests/machine-unit.sh
	sh toolchain/tests/machine-simd.sh
	sh toolchain/tests/machine-copy.sh
	sh toolchain/tests/elf.sh

check-isolated:
	+sh toolchain/tests/isolated.sh

# Optional Apple Silicon synthesis suite. The isolated build excludes Python.
.PHONY: scan-check scan-replay scan-external
scan-check: build/clean
	python3 -B toolchain/tests/test_optimize.py
	python3 -B toolchain/scan/test_scan.py

scan-replay: build/clean
	python3 -B examples/transfer/draw.py --check
	python3 -B examples/transfer/report.py --check --reprove

scan-external:
	python3 -B examples/transfer/check_external.py --words examples/transfer/evidence/words/shared/kernel.h --luma examples/transfer/evidence/luma/shared/kernel.h

.PHONY: schedule-check schedule-replay
schedule-check: build/clean
	python3 -B examples/schedules/test_review.py
	python3 -B toolchain/schedule/test_product.py
	python3 -B toolchain/schedule/test_tiles.py

schedule-replay: build/clean
	python3 -B examples/schedules/report.py --check --reprove

.PHONY: numeric-check numeric-replay
numeric-check: build/clean
	python3 -B toolchain/numeric/test_round.py
	python3 -B toolchain/numeric/test_numeric.py
	python3 -B examples/numeric/test_review.py

numeric-replay: build/clean
	python3 -B examples/numeric/results.py --check --reprove

.PHONY: graph-check graph-replay
graph-check: build/clean
	python3 -B toolchain/graph/test_verify.py --cold
	python3 -B toolchain/graph/test_graph.py
	python3 -B examples/graphs/owners.py
	python3 -B examples/graphs/test_review.py
	python3 -B examples/graphs/objects.py

graph-replay: build/clean
	python3 -B examples/graphs/report.py --check --reprove

ftlc-test:
	$(MAKE) CC="$(FTLC)" bootstrap
	$(MAKE) CC="$(FTLC)" frontend-test loops-test project-test proc-test audio-proof
	$(MAKE) -C examples/audio CC="$(FTLC)" static-check

arena-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/Arena.lean
	sh toolchain/tests/arena.sh
	sh toolchain/tests/arena-mutations.sh

parser-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/CursorCases.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/ProgressCases.lean
	sh toolchain/tests/cursor.sh
	sh toolchain/tests/parser-mutations.sh

self-host-test: build/clean
	sh toolchain/tests/rebuild.sh

model-test: build/clean arena-test parser-test
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/Grammar.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/NativeParse.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/CScalarCases.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/VisitorCases.lean

self-test: model-test
	sh toolchain/tests/self-project.sh
	sh toolchain/tests/front.sh
	sh toolchain/tests/driver-bounds.sh
	sh toolchain/tests/self.sh
	sh toolchain/tests/decisions.sh
