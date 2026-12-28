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
NATIVE := cgrep.c tree.h cjq.c query.c search.c
TOOLS := build/cgrep build/cjq

.PHONY: all verify corpus check rivals bench suite upstream challenge confirm report sanitize clean
all: $(TOOLS)
verify: $(D)/verified

build:
	mkdir -p $@

$(D)/verified: $(CLEAN) project.clean verify.sh $(NATIVE) $(wildcard *.lean) | build
	sh verify.sh

build/cgrep: $(D)/verified
	$(HOST_CC) $(CFLAGS) -I$(D) $(D)/source/cgrep.c -pthread -o $@

build/cjq: $(D)/verified
	$(HOST_CC) $(CFLAGS) -I$(D) $(D)/source/cjq.c -o $@

build/generate: corpus.c | build
	$(HOST_CC) $(CFLAGS) $< -o $@

corpus: build/generate
	sh corpus.sh

check: all corpus
	sh test-grep.sh ./build/cgrep
	sh test-jq.sh ./build/cjq
	sh test-tree.sh ./build/cgrep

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

sanitize: verify corpus
	$(HOST_CC) $(CFLAGS) -O1 -g -I$(D) -fsanitize=address,undefined -fno-sanitize-recover=all \
	    -fno-omit-frame-pointer $(D)/source/cgrep.c -pthread -o build/cgrep-san
	$(HOST_CC) $(CFLAGS) -O1 -g -I$(D) -fsanitize=address,undefined -fno-sanitize-recover=all \
	    -fno-omit-frame-pointer $(D)/source/cjq.c -o build/cjq-san
	sh test-grep.sh ./build/cgrep-san
	sh test-jq.sh ./build/cjq-san
	sh test-tree.sh ./build/cgrep-san

clean:
	rm -rf build
