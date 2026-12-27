# Quiescent collection and storage cost

**M14 retained nearly twice the live storage of M13 after the initial growth phase.** On the benchmark map with 16 shards and 49,152 keys, collecting the 144 retired generations returned 2,093,056 requested bytes. M14 then occupied just 256 bytes more than M13, one 16-byte generation header per active shard. All keys remained accessible.

## Initial growth to 49,152 distinct keys

The columns give requested bytes, including the map and its embedded locks. Active slots count all cells in the current tables, occupied or vacant. M14's pre-collection footprint is also its growth peak in this experiment.

| Shards | Active slots | M13 peak | M13 live | M14 before collection | Generations freed | M14 after collection |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 131,071 | 3,145,888 | 2,097,328 | 4,194,240 | 13 | 2,097,344 |
| 16 | 131,056 | 2,164,528 | 2,099,008 | 4,192,320 | 144 | 2,099,264 |
| 256 | 130,816 | 2,129,968 | 2,125,888 | 4,161,600 | 1,280 | 2,129,984 |

M13 can release a shard's old pair of arrays immediately after migration. Its peak includes the brief overlap of that shard's old and new arrays. M14 keeps every superseded generation until its owner can guarantee that all users have stopped. This lets a reader complete against the generation it originally loaded. Calling cm_collect while a reader might still hold that pointer would violate the API contract.

## Immediate reuse and growth to 98,304 keys

After the first collection, a second collection returned zero. The harness read every key, overwrote it, observed the new value and restored its original value, all without any new allocation. It then inserted a further 49,152 distinct keys, collected again, repeated the reuse checks and destroyed each map.

| Shards | Active slots | M13 peak | M13 live | M14 before collection | Generations freed | M14 after collection |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 262,143 | 6,291,616 | 4,194,480 | 6,291,648 | 1 | 4,194,496 |
| 16 | 262,128 | 4,327,216 | 4,196,160 | 6,293,568 | 16 | 4,196,416 |
| 256 | 261,888 | 4,231,216 | 4,223,040 | 6,324,288 | 256 | 4,227,136 |

All six lifecycles ended at zero tracked blocks and zero live bytes. After the second growth phase each M14 shard had only one retired generation because of the earlier collection. A workload without quiescent periods retains the entire growth chain until destruction.

## How the measurement works

[The native audit](growth.c) runs a single owner, which establishes quiescence at the checkpoints. It links the production M13 and M14 objects used by [the throughput test](README.md). GNU ld wraps references to malloc, calloc, aligned_alloc and free. A fixed-size out-of-line ledger tracks live pointers, allocation sizes and peaks between checkpoints. Report printing runs with tracking off. These are **requested bytes** and exclude allocator metadata, fragmentation, stacks, the audit harness, private allocations inside shared libraries and resident-page effects. The tracked build is for memory accounting only.

[The Python verifier](growth.py) independently reconstructs the key sequence, per-shard occupancies, capacities and expected allocation lifetimes. Growth starts at 15 slots and then doubles the capacity plus one when the next unique key would exceed the half-full threshold. M13 has two arrays of eight bytes per slot each. M14 uses a single allocation of 16 header bytes plus 16 bytes per slot. Each outer map occupies 64 bytes plus 128 per shard. The capacity model agrees with native allocation counts, live bytes, peaks and frees at all 66 checkpoints. For a compacted map the active slot total can also be recovered by removing map and generation headers from the measured footprint and dividing by 16.

Run the following from the extracted project root with the same toolchain. The verifier rebuilds both maps, reruns 589,824 unique inserts across six separate map lifecycles and compares the complete result with [growth.json](growth.json).

```sh
python3 -B bench14/growth.py --check
```
