# Run from this directory after building CLean at the repository root.
FTLC ?= ftlc
ifneq ($(filter default undefined,$(origin CC)),)
CC := $(if $(wildcard /usr/bin/sw_vers),clang,$(FTLC))
endif
CLEAN ?= ../../build/clean
HOST_CC ?= gcc
ifneq ($(wildcard /usr/bin/sw_vers),)
NATIVE_FLAGS := -std=c17 -O3 -mcpu=native -D_DARWIN_C_SOURCE -DSQLITE_THREADSAFE=1 -fPIC
SHARED := -dynamiclib
else
NATIVE_FLAGS := -std=c17 -O3 -march=native -fno-semantic-interposition -DSQLITE_THREADSAFE=1 -fPIC
SHARED := -shared -Wl,-Bsymbolic
endif
WARN := -Wall -Wextra -Werror
SQL := build/sqlite-amalgamation-3550000
ARCHIVE := https://www.sqlite.org/2026/sqlite-amalgamation-3550000.zip
export CC HOST_CC CLEAN NATIVE_FLAGS SHARED

.PHONY: demo repeat report verify search certify mutations source baseline optimized sanitize clean
demo: baseline optimized certify
	$(HOST_CC) $(NATIVE_FLAGS) $(WARN) -I$(SQL) tests/check.c -ldl -o build/check
	$(HOST_CC) $(NATIVE_FLAGS) $(WARN) -I$(SQL) tools/bench.c -ldl -o build/bench
	build/check ./build/upstream.so ./build/fast.so
	build/bench ./build/upstream.so ./build/fast.so $(SQL)/sqlite3.c $(SQL)/sqlite3.h > build/sql.csv
	@echo "Verified patch in build/winner.diff. Raw samples in build/tuning.csv and build/sql.csv."

repeat: demo
	sh tools/repeat.sh
	$(MAKE) report DATA=build

DATA ?= results
report:
	mkdir -p build
	$(HOST_CC) -std=c17 -O2 $(WARN) tools/report.c -o build/report
	build/report $(addprefix $(DATA)/,sql.csv repeat1.csv repeat2.csv control.csv)

build/sqlite.zip:
	mkdir -p build
	curl -fLsS --retry 3 -o $@.part $(ARCHIVE)
	mv $@.part $@

source: build/sqlite.zip
	printf '%s  %s\n' c3408626159420e3096ff78825648787eb92e3e1250ecbae1ea096cfeb1fd782 $< | sha256sum -c -
	unzip -oq $< 'sqlite-amalgamation-3550000/sqlite3.[ch]' -d build
	printf '%s  %s\n' d16663a4682aed21b2e595c68d94758b94c1efba655636093cf18f12b4c1df5a $(SQL)/sqlite3.c | sha256sum -c -

baseline: source
	$(HOST_CC) $(NATIVE_FLAGS) $(SHARED) $(SQL)/sqlite3.c -lm -ldl -pthread -o build/upstream.so

verify: source
	@test -x "$(CLEAN)" || { echo "Build CLean with make at the repo root first."; exit 1; }
	$(HOST_CC) $(NATIVE_FLAGS) $(WARN) tools/tune.c -ldl -o build/tune
	sh tools/verify.sh audited

search: verify
	sh tools/search.sh

optimized: search
	$(HOST_CC) $(NATIVE_FLAGS) $(SHARED) build/optimized.c -lm -ldl -pthread -o build/fast.so

certify: search
	sh tools/verify.sh release

mutations: verify
	sh tests/mutations.sh

sanitize: search
	$(HOST_CC) $(NATIVE_FLAGS) $(WARN) -Ibuild -DKERNEL='"selected.h"' -fsanitize=address,undefined \
	    -fno-sanitize-recover=all -fno-omit-frame-pointer tests/edges.c -o build/sanitize
	build/sanitize

clean:
	rm -rf build
