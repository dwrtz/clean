import ReleaseAcquire
import Channel

namespace SPSC

/-- A logical snapshot, including possibly stale cursors observed by the
    producer (released) and the consumer (published). Caller hypothesis. -/
structure Observation (s : CLean.Channel.Ring UInt64) (released published : Nat) : Prop where
  released_le : released ≤ s.read
  writerWindow : s.write ≤ released + 8
  read_le : s.read ≤ published
  published_le : published ≤ s.write

end SPSC
