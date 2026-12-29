include ../../compiler.mk

CFLAGS ?= -O3 -g0
CPPFLAGS += -Iinclude -Isrc
BASE = -std=c11 -Wall -Wextra -Wpedantic -Werror -ffp-contract=off -pthread
SRC = src/cl48.c
HDR = $(wildcard include/*.h src/*.h src/*.inc)
LDLIBS = -lm -pthread
.PHONY: all test check proof bench lanes paced dedicated hour sanitize tsan lifetime clean
all: build/libcl48.a build/libcl48.so build/cl48 build/clock_lab build/dual_clock build/replay build/budget

# FTLC produces static programs and stores source in its archives. Keep
# the platform linker, interposition tests and sanitizers on native objects.
ifneq ($(IS_FTLC),)
NATIVE_CC := $(HOST_CC)
NATIVE_OBJ := build/host-cl48.o
# FTLC 0.4.28 provides clock_nanosleep but omits this Linux time.h constant.
build/dual_clock build/bench: private CPPFLAGS += -DTIMER_ABSTIME=1
build/host-cl48.o: $(SRC) $(HDR) build/.compiler
	$(HOST_CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -c $< -o $@
else
NATIVE_CC := $(CC)
NATIVE_OBJ := build/cl48.o
PIC := -fPIC
endif

build/cl48.o: $(SRC) $(HDR) build/.compiler
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $(PIC) -c $< -o $@
build/libcl48.a: build/cl48.o
	$(AR) rcs $@ $<
build/libcl48.so: $(NATIVE_OBJ)
	$(NATIVE_CC) -shared -o $@ $< $(LDLIBS)
build/cl48: tools/pipe.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/test: tests/test.c $(SRC) $(HDR) build/.compiler
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -DCL48_TEST tests/test.c $(SRC) -o $@ $(LDLIBS)
build/bench: bench/bench.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
WRAPS = malloc calloc realloc aligned_alloc posix_memalign free sem_init sem_destroy pthread_create pthread_join
ifneq ($(wildcard /usr/bin/sw_vers),)
# ld64 has no GNU --wrap. The test wraps direct calls at source level.
build/lifetime: tests/lifetime.c $(SRC) $(HDR) build/.compiler
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $< -o $@ $(LDLIBS)
else
build/lifetime: tests/lifetime.c $(NATIVE_OBJ)
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(WRAPS:%=-Wl,--wrap=%) $(LDLIBS)
endif
lifetime: build/lifetime
	./build/lifetime
build/transfers-test: tests/transfers.c src/transfers.h include/cl48.h build/.compiler
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $< -o $@
test: all build/test build/pipe_test build/transfers-test
	./build/test
	./build/pipe_test
	./build/transfers-test
build/lanes: bench/lanes.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
bench: build/bench
	./build/bench
build/hour: tests/hour.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
hour: build/hour
	./build/hour
dedicated: build/bench
	./build/bench --dedicated
paced: build/bench
	./build/bench --paced
lanes: build/lanes
	./build/lanes
sanitize: async-sanitize | build
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer tests/test.c $(SRC) -o build/sanitize $(LDLIBS)
	ASAN_OPTIONS=detect_leaks=0 ./build/sanitize
tsan: async-tsan | build
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=thread -fno-omit-frame-pointer tests/test.c $(SRC) -o build/tsan $(LDLIBS)
	TSAN_OPTIONS=halt_on_error=1 ./build/tsan
clean:
	rm -rf build

build/clock_lab: tools/clock_lab.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/async_bench: bench/async_bench.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/interp.so: tests/interp.c $(HDR) build/.compiler
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -shared $< -o $@ $(LDLIBS)
build/test_async: tests/async.c $(SRC) $(HDR) build/.compiler
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -DCL48_TEST tests/async.c $(SRC) -o $@ $(LDLIBS)
build/budget-test: tests/budget.c $(SRC) $(HDR) build/.compiler
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -DCL48_TEST tests/budget.c $(SRC) -o $@ $(LDLIBS)
build/dual_clock: tools/dual_clock.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)

.PHONY: async-test async-proof async-bench async-lab async-sanitize async-tsan
async-test: build/replay build/test_async async-lab build/clock_check build/quality lifetime
	./build/test_async
	./build/replay results/order.csv > build/replay.csv
	./build/replay results/order_1024.csv > build/replay_1024.csv
	./build/clock_check
	./build/quality async
async-lab: build/clock_lab
	./build/clock_lab build/async.csv build/clock_summary.csv
async-bench: build/async_bench
	./build/async_bench
async-sanitize: | build
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer tests/async.c $(SRC) -o build/async_sanitize $(LDLIBS)
	ASAN_OPTIONS=detect_leaks=0 ./build/async_sanitize
async-tsan: | build
	$(NATIVE_CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=thread -fno-omit-frame-pointer tests/async.c $(SRC) -o build/async_tsan $(LDLIBS)
	TSAN_OPTIONS=halt_on_error=1 ./build/async_tsan
build/replay: tools/replay.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/budget: tools/budget.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)

.PHONY: verified native-check static-check budget quality integrity compare-transfers
proof async-proof: verified
verified:
	$(MAKE) -C ../.. audio-proof
check: native-check verified
budget: build/budget-test build/budget
	./build/budget-test
	./build/budget results/order.csv 256 1024
	./build/budget results/order_1024.csv 256 1024
	@./build/budget results/order.csv 96 256 >build/underrun.log 2>&1; test $$? = 1
	grep -q '^underrun event=18865 ' build/underrun.log
	@./build/budget results/order_1024.csv 256 512 >build/overflow.log 2>&1; test $$? = 1
	grep -q '^overflow event=3405 ' build/overflow.log
native-check: integrity test async-test quality budget
static-check: build/test build/test_async build/transfers-test quality budget
	./build/test
	./build/test_async
	./build/transfers-test
	./build/quality async

# Compare an entire linked ASRC test program on FTLC because its .o files
# store source. On native object backends compare the processor objects.
ifneq ($(IS_FTLC),)
COMPARE = -DCL48_TEST tests/async.c "$(PROOF)/cl48.c" $(LDLIBS)
else
COMPARE = -fPIC -c "$(PROOF)/cl48.c"
endif
compare-transfers:
	@test -f "$(PROOF)/checked.h" && test -f "$(PROOF)/input.c"
	cp src/cl48.c "$(PROOF)/cl48.c"
	cp "$(PROOF)/input.c" "$(PROOF)/transfers.h"
	$(CC) -I"$(PROOF)" $(CPPFLAGS) $(BASE) $(CFLAGS) $(COMPARE) -o "$(PROOF)/original"
	cp "$(PROOF)/checked.h" "$(PROOF)/transfers.h"
	$(CC) -I"$(PROOF)" $(CPPFLAGS) $(BASE) $(CFLAGS) $(COMPARE) -o "$(PROOF)/regenerated"
	cmp "$(PROOF)/original" "$(PROOF)/regenerated"

build/pipe_test: tests/pipe_test.c build/libcl48.a | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/clock_check: tests/clock_check.c build/libcl48.a | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/quality: tests/quality.c tests/interp.c build/libcl48.a $(HDR) | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $(filter %.c %.a,$^) -o $@ $(LDLIBS)
quality: build/quality
	./build/quality fixed
integrity:
	sha256sum --check --quiet tests/evidence.sha256
