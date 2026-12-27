
namespace SPSC
open CLean.ReleaseAcquire

private def order (enabled : Bool) (name : String) :=
  "memory_order_" ++ if enabled then name else "relaxed"

/-- Changing one of the four handoffs changes both the C spelling and
    the synchronizes-with edges available in the execution graph. -/
private def layout (o : Orders) : String :=
  r##"#ifndef EXAMPLE_CHANNEL_H
#define EXAMPLE_CHANNEL_H
#include <stdatomic.h>
#include <stdint.h>

#define CHANNEL_CAP 8ULL

/* One producer owns write, one consumer owns read. Each is on a
   separate cache line on machines with 64-byte lines. */
struct channel {
    _Alignas(64) _Atomic uint64_t write;
    _Alignas(64) _Atomic uint64_t read;
    _Alignas(64) uint64_t slots[CHANNEL_CAP];
};

static inline void channel_init(struct channel *c,uint64_t position) {
    atomic_init(&c->write,position);
    atomic_init(&c->read,position);
}

static inline int channel_push(struct channel *c,uint64_t value) {
    uint64_t w=atomic_load_explicit(&c->write,memory_order_relaxed);
    uint64_t r=atomic_load_explicit(&c->read,"## ++ order o.producerAcquire "acquire" ++ r##");
    if (w-r < CHANNEL_CAP) {
        uint64_t index=w % CHANNEL_CAP;
        c->slots[index]=value;
        uint64_t next=w+1ULL;
        atomic_store_explicit(&c->write,next,"## ++ order o.producerRelease "release" ++ r##");
        return 1;
    }
    return 0;
}

static inline int channel_pop(struct channel *c,uint64_t *value) {
    uint64_t r=atomic_load_explicit(&c->read,memory_order_relaxed);
    uint64_t w=atomic_load_explicit(&c->write,"## ++ order o.consumerAcquire "acquire" ++ r##");
    if (w-r != 0ULL) {
        uint64_t index=r % CHANNEL_CAP;
        *value=c->slots[index];
        uint64_t next=r+1ULL;
        atomic_store_explicit(&c->read,next,"## ++ order o.consumerRelease "release" ++ r##");
        return 1;
    }
    return 0;
}
#endif
"##

set_option maxRecDepth 8192

theorem header : channelSource = layout synchronized := by rfl

theorem ordering {o : Orders} (bound : channelSource = layout o) : o = synchronized := by
  obtain ⟨a,b,c,d⟩ := o
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact False.elim ((by decide +kernel : channelSource ≠ layout _) bound)

/-- These are the admission tests extracted from the C source. The
    identities of the observed modifications are part of the history. -/
structure Admitted (h : History) : Prop where
  push : ∀ i, i < h.writes → canPush (h.counter i) (h.counter (h.released i))
  pop : ∀ j, j < h.reads → canPop (h.counter (h.published j)) (h.counter j)

variable {h : History} {o : Orders} {i j : Nat}

theorem graph (bound : channelSource = layout o) (c : Coherent o h) (ok : Admitted h) :
    Execution 8 h := by
  have eq := ordering bound
  rw [eq] at c
  exact ⟨by decide, by decide, by decide, c, ok.push, ok.pop⟩

/-- Every cross-thread conflict on the same non-atomic payload slot is
    happens-before ordered, even across repeated counter rollovers. -/
theorem raceFree (c : Coherent synchronized h) (ok : Admitted h)
    (w : i < h.writes) (r : j < h.reads)
    (same : writeSlot (h.counter i) = readSlot (h.counter j)) :
    HB synchronized h (write i) (read j) ∨ HB synchronized h (read j) (write i) :=
  (graph header c ok).racesExcluded w r same

theorem uniqueVisible (c : Coherent synchronized h) (ok : Admitted h)
    (r : j < h.reads) : Visible 8 h i j ↔ i = j :=
  (graph header c ok).visible r

theorem fifo (c : Coherent synchronized h) (ok : Admitted h)
    (sent received : Nat → UInt64)
    (observed : ∀ j, j < h.reads → ∃ i, Visible 8 h i j ∧ received j = sent i) :
    ∀ j, j < h.reads → received j = sent j :=
  (graph header c ok).fifo sent received observed

end SPSC
