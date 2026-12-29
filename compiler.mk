# Override Make's built-in CC=cc while respecting the environment and command line.
.DEFAULT_GOAL := all
FTLC ?= ftlc
HOST_CC ?= gcc
ifneq ($(filter default undefined,$(origin CC)),)
CC := $(if $(wildcard /usr/bin/sw_vers),clang,$(FTLC))
endif
IS_FTLC := $(or $(filter ftlc,$(notdir $(CC))),$(filter $(FTLC),$(CC)))
export CC FTLC HOST_CC

# FTLC archives source in .o files. Rebuild on every backend switch, even
# when switching back to a previously used compiler in the same checkout.
compiler_id := $(CC) $(FTLC) $(HOST_CC)
# macOS ships GNU Make 3.81, before the file function was introduced.
ifneq ($(shell cat build/.compiler 2>/dev/null),$(compiler_id))
.PHONY: build/.compiler
endif

build:
	mkdir -p $@

build/.compiler: | build
	@command -v "$(CC)" >/dev/null || { echo "Missing $(CC). Install FTLC or select a C compiler with CC=gcc." >&2; exit 1; }
	@printf '%s\n' "$(compiler_id)" > $@
