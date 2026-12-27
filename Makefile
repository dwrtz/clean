CC ?= cc
LEAN ?= lean
export CC LEAN
MAP := milestones/m18
TOOLS := $(wildcard toolchain/verify/*.lean) $(wildcard toolchain/*.[ch]) toolchain/Contracts.lean toolchain/bootstrap.sh

.PHONY: all bootstrap demo audio-demo integrity proof verify check replay audio-proof \
        native-check mutations frontend-test self-test arena-test parser-test loops-test check-isolated
all: build/clean

build/clean: $(TOOLS)
	sh toolchain/bootstrap.sh

bootstrap:
	sh toolchain/bootstrap.sh

demo: build/clean-delayed
	./build/clean-delayed

build/clean-delayed: $(MAP)/delayed_example.c $(MAP)/runtime/delayed_map.c $(wildcard $(MAP)/*.h $(MAP)/runtime/*.h)
	mkdir -p build
	$(CC) -I$(MAP) -std=c17 -O3 -pthread -Wall -Wextra -Werror $(filter %.c,$^) -o $@

audio-demo:
	$(MAKE) -C audio all
	./audio/build/dual_clock --quick

integrity:
	@set -e; for manifest in milestones/*/SHA256SUMS; do \
	    echo "Checking $$manifest"; \
	    (cd "$$(dirname "$$manifest")" && sha256sum --check --quiet SHA256SUMS); \
	done
	$(MAKE) -C audio integrity

proof: build/clean
	cd $(MAP) && "$(LEAN)" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
	    -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/delayed/Checked.lean

verify: build/clean
	./build/clean map

replay: build/clean
	./build/clean replay

audio-proof: build/clean
	@set -e; t=$$(mktemp -d build/audio.XXXXXXXX); \
	    trap 'rm -rf "$$t"' EXIT; \
	    ./build/clean audio "$$t/proofs"; \
	    cmp audio/src/transfers.h "$$t/proofs/transfers/input.c"; \
	    $(MAKE) -C audio compare-transfers PROOF="$(CURDIR)/$$t/proofs/transfers"

native-check:
	$(MAKE) -C audio native-check

frontend-test: build/clean
	sh toolchain/tests/frontend.sh

mutations: build/clean
	sh toolchain/tests/audio-mutations.sh

check: self-test integrity demo verify audio-proof frontend-test loops-test native-check mutations

loops-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/LoopCases.lean
	sh toolchain/tests/loops.sh
	sh toolchain/tests/loop-reject.sh

check-isolated:
	+sh toolchain/tests/isolated.sh

arena-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/Arena.lean
	sh toolchain/tests/arena.sh
	sh toolchain/tests/arena-mutations.sh

parser-test: build/clean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/CursorCases.lean
	LEAN_PATH=build/verify "$(LEAN)" -j2 -DwarningAsError=true toolchain/tests/ProgressCases.lean
	sh toolchain/tests/cursor.sh
	sh toolchain/tests/parser-mutations.sh

self-test: build/clean arena-test parser-test
	LEAN_PATH=build/verify "$(LEAN)" -j2 -s65536 -DwarningAsError=true toolchain/tests/Grammar.lean
	sh toolchain/tests/self.sh
	sh toolchain/tests/decisions.sh
