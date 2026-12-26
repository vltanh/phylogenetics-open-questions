"""Check asynchronous ownership against the unchanged serial task expression."""

from collections import Counter
from copy import deepcopy
from itertools import permutations
from random import Random

from protocol import Event, Job, Run, metadata_winner, reachable, serial, task_seed, traffic, value_broadcast


def check_finish(run):
    assert not run.pending
    assert run.result() == serial(run.jobs, run.root, run.epoch, run.solve)
    assert (run.bytes, run.messages) == traffic(run.jobs, run.root, run.owners, len(run.records))
    committed = {key for owner in run.records for key, record in owner.items()
                 if record.committed == 1 and record.state == "committed"}
    assert committed == reachable(run.jobs, run.root)


def signature(run):
    records = tuple(tuple(
        (job, entry.state, tuple(entry.ordered), tuple(sorted(entry.seen_slots)),
         tuple(sorted(entry.subscribers)), tuple(sorted(entry.notified)), entry.result,
         entry.committed)
        for job, entry in sorted(rank.items())) for rank in run.records)
    return (records, tuple(sorted(map(repr, run.pending))), tuple(run.bytes),
            tuple(run.messages), frozenset(run.logical_sends))


def explore_small():
    # Job 0 is used twice, once by root and once by job 1; either offer may be late.
    jobs = {0: Job((), 11, 100), 1: Job((0,), 13, 120), 2: Job((0, 1), 17, 170)}
    owners = (0, 1, 2)
    queue = [Run(jobs, 2, owners, 3, 3)]
    seen = set()
    terminals = 0
    while queue:
        run = queue.pop()
        key = signature(run)
        if key in seen:
            continue
        seen.add(key)
        if not run.pending:
            check_finish(run)
            terminals += 1
        else:
            for i in range(len(run.pending)):
                other = deepcopy(run)
                other.step(i)
                queue.append(other)
    assert terminals > 0
    return len(seen)


def exercise_random(rng):
    checks, count = 0, 0
    for i in range(270):
        ranks = rng.randrange(1, 12)
        total = rng.randrange(2, 26)
        jobs = {}
        for j in range(total):
            # Lower IDs are predecessors, so the same exact job can be shared.
            children = tuple(rng.randrange(j) for _ in range(rng.randrange(4))) if j else ()
            jobs[j] = Job(children, rng.randrange(12, 40), rng.randrange(70, 2600))
        if not jobs[total-1].children:
            jobs[total-1] = Job((0,), 26, 740)
        owners = tuple(rng.randrange(ranks) for _ in jobs)
        epoch = i+1
        run = Run(jobs, total-1, owners, ranks, epoch)
        run.pending.extend([Event(epoch-1, "offer", 0),
                            Event(epoch-1, "result", total-1, 0, 0, "stale")])
        while run.pending:
            run.step(rng.randrange(len(run.pending)), duplicate=rng.randrange(3) != 0)
            count += 1
        check_finish(run)
        assert run.stale == 2
        checks += 1
    return checks, count


def check_portfolio(rng):
    for ranks in range(1, 258):
        items = [(rng.randrange(7), i) for i in range(ranks)]
        rng.shuffle(items)
        score, winner = metadata_winner(items)
        assert (score, winner) == min(items)
        informed = {winner}
        outgoing = Counter()
        for source, target in value_broadcast(ranks, winner):
            assert source in informed and target not in informed
            informed.add(target)
            outgoing[source] += 1
        assert informed == set(range(ranks)) and max(outgoing.values(), default=0) <= 2


def check_private_subtrees():
    # A rooted private comb is uniquely identified by its nested clades.
    for m in range(2, 7):
        encodings = set()
        count = 0
        for order in permutations(range(1, m+1)):
            current = frozenset({0})
            clades = []
            for label in order:
                current = current | {label}
                clades.append(current)
            encodings.add(tuple(clades))
            count += 1
        assert len(encodings) == count


def sample_traffic(rng):
    leaves, ranks = 1024, 32
    jobs = {i: Job((), 72, 16*40) for i in range(leaves)}
    layer = list(jobs)
    while len(layer) > 1:
        following = []
        for a, b in zip(layer[::2], layer[1::2]):
            v = len(jobs)
            jobs[v] = Job((a,b), 72, jobs[a].output_bytes + jobs[b].output_bytes)
            following.append(v)
        layer = following
    root, = layer
    owners = tuple(task_seed(5, i, "owner") % ranks for i in jobs)
    run = Run(jobs, root, owners, ranks, 5)
    while run.pending:
        run.step(rng.randrange(len(run.pending)))
    check_finish(run)
    busiest = max(run.bytes)
    aggregate = sum(run.bytes)//2
    assert busiest < aggregate
    print(f"Synthetic {len(jobs):,}-task hierarchy on {ranks} owners: "
          f"{aggregate:,} logical bytes across the cut, {busiest:,} at the busiest owner.")


if __name__ == "__main__":
    rng = Random(411413)
    exhaustive = explore_small()
    trials, events = exercise_random(rng)
    check_portfolio(rng)
    check_private_subtrees()
    print(f"Explored {exhaustive:,} small states and tested {trials} schedules with {events:,} events.")
    print("Compared every root to the frozen ordered serial expression and every byte count to the cut formula.")
    print("Checked exact tie-broken portfolio reduction, guide broadcast and private-comb counts.")
    sample_traffic(rng)
