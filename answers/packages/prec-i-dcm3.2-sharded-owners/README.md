# Sharding the subproblem database of PRec-I-DCM3

**Question** `prec-i-dcm3.2`

Each original PRec-I-DCM3 task has an owner. Its children send
results directly to the parent's original numbered slots. Task
identities and seeds are fixed for the guide-tree epoch, and the
original Strict Consensus Merger expression is evaluated in order.
Late subscriptions, repeated notifications and old epochs have
explicit rules in the protocol.

The draft gives a logical traffic formula, bounds owner load under
weighted placement and shows a worst-case transfer requirement
for producing a complete SCM output at a specified rank.
A distributed minimum compares global-search scores without
collecting all candidate trees on one rank.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)

Run the event-order and archive checks from this directory.

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

The executable model simulates logical ranks and an immutable reference
DAG. Order-sensitive mock results test the protocol, which accepts
fixed deterministic solver and merge callbacks. Native PRec-I-DCM3
integration, owner crash recovery and hardware scaling remain open.
Eight Lean proofs are unfinished, with compilation and Comparator
evaluation deferred.
