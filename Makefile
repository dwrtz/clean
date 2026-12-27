CC ?= cc
LEAN ?= lean
PYTHON ?= python3

.PHONY: demo audio-demo integrity proof verify check replay
demo: build/clean-delayed
	./build/clean-delayed

build/clean-delayed: toolchain/delayed_example.c toolchain/runtime/delayed_map.c $(wildcard toolchain/*.h toolchain/runtime/*.h)
	mkdir -p build
	$(CC) -Itoolchain -std=c17 -O3 -pthread -Wall -Wextra -Werror $(filter %.c,$^) -o $@

audio-demo:
	$(MAKE) -C audio all
	./audio/build/dual_clock --quick

integrity:
	@set -e; for manifest in toolchain/SHA256SUMS milestones/*/SHA256SUMS; do \
	    echo "Checking $$manifest"; \
	    (cd "$$(dirname "$$manifest")" && sha256sum --check --quiet SHA256SUMS); \
	done

proof:
	cd toolchain && "$(LEAN)" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 \
	    -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/delayed/Checked.lean

verify:
	cd toolchain && "$(PYTHON)" -B delayed.py verify projects/table

check: integrity demo verify
	cd toolchain && "$(PYTHON)" -B -m unittest discover -s tests
	$(MAKE) -C audio check

replay:
	cd toolchain && "$(PYTHON)" -B -u check.py --full
