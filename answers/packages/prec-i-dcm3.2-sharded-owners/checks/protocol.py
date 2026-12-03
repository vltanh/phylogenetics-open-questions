"""Executable event model of sharded Rec-I-DCM3 task ownership."""

from dataclasses import dataclass, field
from functools import cache
from hashlib import blake2b


@dataclass(frozen=True)
class Job:
    children: tuple
    offer_bytes: int
    output_bytes: int


@dataclass(frozen=True)
class Event:
    epoch: int
    kind: str
    job: int
    parent: int = -1
    slot: int = -1
    result: object = None


@dataclass
class Record:
    state: str = "ready"
    ordered: list = field(default_factory=list)
    seen_slots: set = field(default_factory=set)
    subscribers: set = field(default_factory=set)
    notified: set = field(default_factory=set)
    result: object = None
    committed: int = 0


def task_seed(epoch, job, stage):
    return int.from_bytes(blake2b(repr((epoch, job, stage)).encode(), digest_size=8).digest(), "big")


def fingerprint(epoch, job, root, child_results):
    """Order-sensitive mock for the fixed base solver, SCM, and refinement."""
    if not child_results:
        state = ("leaf", epoch, job, task_seed(epoch, job, "leaf"))
    elif root:
        state = ("root-SCM", child_results)
    else:
        state = ("SCM-and-refinement", child_results, task_seed(epoch, job, "refine"))
    return blake2b(repr(state).encode(), digest_size=16).hexdigest()


def serial(jobs, root, epoch, solve=fingerprint):
    @cache
    def eval_job(job):
        children = tuple(eval_job(child) for child in jobs[job].children)
        return solve(epoch, job, job == root, children)
    return eval_job(root)


class Run:
    """Owner-computes baseline. Deliver events in any order, with duplicates."""

    def __init__(self, jobs, root, owners, ranks, epoch, solve=fingerprint):
        self.jobs = jobs
        self.root = root
        self.owners = owners
        self.epoch = epoch
        self.solve = solve
        self.records = [{} for _ in range(ranks)]
        self.pending = [Event(epoch, "offer", root)]
        self.bytes = [0] * ranks
        self.messages = [0] * ranks
        self.logical_sends = set()
        self.stale = 0

    def _record(self, job):
        return self.records[self.owners[job]][job]

    def _emit(self, event, sender=-1, size=0, duplicate=False):
        self.pending.append(event)
        if duplicate and event.kind in ("offer", "result"):
            self.pending.append(event)
        end = self.owners[event.job]
        if sender >= 0 and self.owners[sender] != end:
            start = self.owners[sender]
            key = event.epoch, event.kind, event.job, event.parent, event.slot
            assert key not in self.logical_sends
            self.logical_sends.add(key)
            self.bytes[start] += size
            self.bytes[end] += size
            self.messages[start] += 1
            self.messages[end] += 1

    def _notify(self, job, pair, duplicate):
        record = self._record(job)
        if pair in record.notified or record.state != "committed":
            return
        record.notified.add(pair)
        parent, slot = pair
        self._emit(Event(self.epoch, "result", parent, job, slot, record.result),
                   job, self.jobs[job].output_bytes, duplicate)

    def _commit(self, job, children, duplicate):
        record = self._record(job)
        assert record.state in ("ready", "merge-ready")
        record.result = self.solve(self.epoch, job, job == self.root, children)
        record.state = "committed"
        record.committed += 1
        for pair in sorted(record.subscribers):
            self._notify(job, pair, duplicate)

    def step(self, index, duplicate=False):
        event = self.pending.pop(index)
        if event.epoch != self.epoch:
            self.stale += 1
            return
        job = event.job
        owner = self.owners[job]
        entries = self.records[owner]
        if event.kind == "offer":
            if job not in entries:
                entries[job] = Record()
                self._emit(Event(self.epoch, "discover", job))
            if event.parent >= 0:
                pair = event.parent, event.slot
                entries[job].subscribers.add(pair)
                self._notify(job, pair, duplicate)
            return
        record = entries[job]
        if event.kind == "discover":
            if record.state != "ready":
                return
            child_ids = self.jobs[job].children
            if not child_ids:
                self._commit(job, (), duplicate)
                return
            record.state = "waiting"
            record.ordered = [None] * len(child_ids)
            for slot, child in enumerate(child_ids):
                self._emit(Event(self.epoch, "offer", child, job, slot),
                           job, self.jobs[child].offer_bytes, duplicate)
        elif event.kind == "result":
            assert self.jobs[job].children[event.slot] == event.parent
            if event.slot in record.seen_slots:
                assert record.ordered[event.slot] == event.result
                return
            assert record.state == "waiting"
            record.ordered[event.slot] = event.result
            record.seen_slots.add(event.slot)
            if len(record.seen_slots) == len(record.ordered):
                record.state = "merge-ready"
                self._emit(Event(self.epoch, "merge", job))
        elif event.kind == "merge":
            if record.state == "merge-ready":
                self._commit(job, tuple(record.ordered), duplicate)
        else:
            raise ValueError("unknown event")

    def result(self):
        root = self._record(self.root)
        assert root.state == "committed"
        return root.result


def reachable(jobs, root):
    found = set()
    queue = [root]
    while queue:
        q = queue.pop()
        if q not in found:
            found.add(q)
            queue.extend(jobs[q].children)
    return found


def traffic(jobs, root, owners, ranks):
    """Logical cut traffic for the owner-computes protocol."""
    byte_counts, messages = [0] * ranks, [0] * ranks
    for parent in reachable(jobs, root):
        for child in jobs[parent].children:
            s, t = owners[child], owners[parent]
            if s != t:
                for rank in (s, t):
                    byte_counts[rank] += jobs[child].offer_bytes + jobs[child].output_bytes
                    messages[rank] += 2
    return byte_counts, messages


def metadata_winner(scores):
    """Binary reduction of lexicographic (parsimony score, candidate slot)."""
    layer = list(scores)
    if not layer:
        raise ValueError("each epoch requires at least one portfolio result")
    while len(layer) > 1:
        layer = [min(layer[i:i+2]) for i in range(0, len(layer), 2)]
    return layer[0]


def value_broadcast(ranks, source):
    """Map an implicit binary tree onto ranks with the winning slot as root."""
    ordered = (source, *(rank for rank in range(ranks) if rank != source))
    for i in range(1, len(ordered)):
        yield ordered[(i-1)//2], ordered[i]
