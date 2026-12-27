CC ?= cc
CFLAGS ?= -O3 -g0
CPPFLAGS += -Iinclude -Isrc
BASE = -std=c11 -Wall -Wextra -Wpedantic -Werror -ffp-contract=off -pthread
SRC = src/cl48.c
HDR = $(wildcard include/*.h src/*.h src/*.inc)
LDLIBS = -lm -pthread
.PHONY: all test check proof bench lanes paced dedicated hour sanitize tsan lifetime clean
all: build/libcl48.a build/libcl48.so build/cl48 build/clock_lab build/dual_clock build/replay

build:
	mkdir -p $@
build/cl48.o: $(SRC) $(HDR) | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -c $< -o $@
build/libcl48.a: build/cl48.o
	$(AR) rcs $@ $<
build/libcl48.so: build/cl48.o
	$(CC) -shared -o $@ $< $(LDLIBS)
build/cl48: tools/pipe.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/test: tests/test.c $(SRC) $(HDR) | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -DCL48_TEST tests/test.c $(SRC) -o $@ $(LDLIBS)
build/bench: bench/bench.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
WRAPS = malloc calloc realloc aligned_alloc posix_memalign free sem_init sem_destroy pthread_create pthread_join
build/lifetime: tests/lifetime.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(WRAPS:%=-Wl,--wrap=%) $(LDLIBS)
lifetime: build/lifetime
	./build/lifetime
build/transfers-test: tests/transfers.c src/transfers.h include/cl48.h | build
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
	$(CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer tests/test.c $(SRC) -o build/sanitize $(LDLIBS)
	ASAN_OPTIONS=detect_leaks=0 ./build/sanitize
tsan: async-tsan | build
	$(CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=thread -fno-omit-frame-pointer tests/test.c $(SRC) -o build/tsan $(LDLIBS)
	TSAN_OPTIONS=halt_on_error=1 ./build/tsan
clean:
	rm -rf build

build/clock_lab: tools/clock_lab.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/async_bench: bench/async_bench.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)
build/interp.so: tests/interp.c $(HDR) | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -shared $< -o $@ $(LDLIBS)
build/test_async: tests/async.c $(SRC) $(HDR) | build
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -DCL48_TEST tests/async.c $(SRC) -o $@ $(LDLIBS)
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
	$(CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer tests/async.c $(SRC) -o build/async_sanitize $(LDLIBS)
	ASAN_OPTIONS=detect_leaks=0 ./build/async_sanitize
async-tsan: | build
	$(CC) $(CPPFLAGS) $(BASE) -O1 -g -no-pie -DCL48_TEST -fsanitize=thread -fno-omit-frame-pointer tests/async.c $(SRC) -o build/async_tsan $(LDLIBS)
	TSAN_OPTIONS=halt_on_error=1 ./build/async_tsan
build/replay: tools/replay.c build/libcl48.a
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) $^ -o $@ $(LDLIBS)

.PHONY: verified native-check quality integrity compare-transfers
proof async-proof: verified
verified:
	$(MAKE) -C .. audio-proof
check: native-check verified
native-check: integrity test async-test quality

# Compare the complete optimized processor with each version of the inline
# header staged beside the same C source. No probes enter the release build.
compare-transfers:
	@test -f "$(PROOF)/checked.h" && test -f "$(PROOF)/input.c"
	cp src/cl48.c "$(PROOF)/cl48.c"
	cp "$(PROOF)/input.c" "$(PROOF)/transfers.h"
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -c "$(PROOF)/cl48.c" -o "$(PROOF)/original.o"
	cp "$(PROOF)/checked.h" "$(PROOF)/transfers.h"
	$(CC) $(CPPFLAGS) $(BASE) $(CFLAGS) -fPIC -c "$(PROOF)/cl48.c" -o "$(PROOF)/regenerated.o"
	cmp "$(PROOF)/original.o" "$(PROOF)/regenerated.o"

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
