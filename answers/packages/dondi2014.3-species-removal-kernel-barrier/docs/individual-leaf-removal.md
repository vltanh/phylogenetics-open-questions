# Individual leaf removal

Polynomial kernelization for Minimum Leaf Removal remains open. The following observation concerns individual leaf occurrences.

Deleting one gene-leaf occurrence can turn at most one surviving formerly apparent vertex into a non-apparent vertex. To see this, let the removed occurrence have label `x`. Only its ancestors can change child label sets. Among those ancestors, let `v` be the lowest one whose other child contains another occurrence of `x`, if it exists. Below `v`, no child intersection contains `x`. Above `v`, the child on the removed leaf's path still contains the occurrence from the other child of `v`. Thus an intersection can lose `x` only at `v`. No other label changes. If `v` is suppressed, there is no affected surviving vertex. A former speciation remains a speciation or is suppressed, since its two retained child label sets remain separated by the same species-tree split.

It follows that a sequence of `k` leaf deletions creates at most `k` new non-apparent duplications, counting creation events.
