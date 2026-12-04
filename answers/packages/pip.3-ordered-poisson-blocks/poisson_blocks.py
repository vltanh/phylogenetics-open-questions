"""Collapsed PIP with Poisson interval shocks and insertable block tracks."""

from bisect import bisect_right
from dataclasses import dataclass
from functools import cached_property
from itertools import accumulate
from math import exp, expm1, inf, isfinite, lgamma, log, log1p
from random import Random

GAP = -1
ZERO = -inf


def log_positive(x):
    return log(x) if x > 0 else ZERO


def log_add(a, b):
    if a < b:
        a, b = b, a
    return a if b == ZERO else a + log1p(exp(b-a))


def log_sum(values):
    result = ZERO
    for value in values:
        result = log_add(result, value)
    return result


@dataclass(frozen=True)
class Tree:
    parent: tuple[int, ...]
    duration: tuple[float, ...]

    def __post_init__(self):
        if not self.parent or len(self.parent) != len(self.duration):
            raise ValueError("each tree node needs a parent entry and a duration")
        if self.parent[0] != -1 or self.duration[0] != 0:
            raise ValueError("node zero must be the root")
        for i in range(1, len(self.parent)):
            if not 0 <= self.parent[i] < i or not isfinite(self.duration[i]) or self.duration[i] <= 0:
                raise ValueError("positive edges must be given in parent-before-child order")

    @cached_property
    def children(self):
        children = [[] for _ in self.parent]
        for i in range(1, len(self.parent)):
            children[self.parent[i]].append(i)
        return tuple(tuple(x) for x in children)

    @cached_property
    def leaves(self):
        return tuple(i for i, children in enumerate(self.children) if not children)

    @cached_property
    def leaf_masks(self):
        masks = [0 for _ in self.parent]
        for j, leaf in enumerate(self.leaves):
            masks[leaf] = 1 << j
        for i in range(len(self.parent)-1, 0, -1):
            masks[self.parent[i]] |= masks[i]
        return tuple(masks)

    @cached_property
    def edge_offsets(self):
        return tuple(accumulate(self.duration))


@dataclass(frozen=True)
class Shock:
    edge: int
    time: float
    left: float
    right: float


@dataclass(frozen=True)
class Block:
    edge: int
    time: float
    anchor: float
    size: int
    cuts: tuple[Shock, ...] = ()


@dataclass(frozen=True)
class Events:
    shocks: tuple[Shock, ...] = ()
    blocks: tuple[Block, ...] = ()


@dataclass(frozen=True)
class Model:
    tree: Tree
    alphabet_size: int
    point_rate: float
    death_rate: float
    decay_rate: float
    shock_rate: float = 0.
    block_rate: float = 0.
    track_point_rate: float = 0.
    track_shock_rate: float = 0.
    block_stop: float = .5

    def __post_init__(self):
        rates = (self.point_rate, self.death_rate, self.decay_rate,
                 self.shock_rate, self.block_rate, self.track_point_rate, self.track_shock_rate)
        if (self.alphabet_size < 1 or self.point_rate <= 0 or self.death_rate <= 0
                or any(not isfinite(x) or x < 0 for x in rates)
                or not 0 < self.block_stop <= 1):
            raise ValueError("invalid alphabet, point/death rates, or long-event rates")

    def validate_events(self, events):
        marked_cuts = tuple(cut for block in events.blocks for cut in block.cuts)
        for event in (*events.shocks, *events.blocks, *marked_cuts):
            if not 1 <= event.edge < len(self.tree.parent):
                raise ValueError("every long event must be on a tree edge")
            if not 0 < event.time < self.tree.duration[event.edge]:
                raise ValueError("long-event time must be interior to its edge")
        if any(not 0 <= s.left < s.right <= 1 for s in (*events.shocks, *marked_cuts)):
            raise ValueError("invalid coordinate interval")
        if any(not 0 < b.anchor < 1 or b.size < 2 for b in events.blocks):
            raise ValueError("invalid block anchor or length")
        if len(events.blocks) != len({b.anchor for b in events.blocks}):
            raise ValueError("block anchors must be distinct")
        for block in events.blocks:
            if any(not on_track(self.tree, block, s.edge, s.time) for s in block.cuts):
                raise ValueError("track shocks must lie in the region below their block")

    def check_columns(self, columns):
        n = len(self.tree.leaves)
        for col in columns:
            if len(col) != n or all(x == GAP for x in col):
                raise ValueError("every column must have one entry per leaf and a nongap")
            if any(x < GAP or x >= self.alphabet_size for x in col):
                raise ValueError("column contains a symbol outside the model alphabet")


@dataclass(frozen=True)
class Cell:
    log_intensities: tuple[float, ...]
    nonempty_mass: float

    def scaled(self, width):
        return Cell(tuple(x+log(width) for x in self.log_intensities), width*self.nonempty_mass)


@dataclass(frozen=True)
class Atom:
    log_nonempty_probabilities: tuple[float, ...]
    log_empty_probability: float


def pruning(model, column, latest):
    """Given this cut geometry, return log likelihood conditional on a live state."""
    q = model.alphabet_size
    tree = model.tree
    observed = 0
    result = [None]*len(tree.parent)
    for j, (leaf, state) in enumerate(zip(tree.leaves,column)):
        if state != GAP:
            observed |= 1<<j
        result[leaf] = tuple(0. if state == a else ZERO for a in range(q))
    for v in range(len(tree.parent)-1, -1, -1):
        if not tree.children[v]:
            continue
        child_factors = []
        for c in tree.children[v]:
            absent = (tree.leaf_masks[c] & observed) == 0
            if latest[c] is not None:
                child_factors.append((0. if absent else ZERO,)*q)
                continue
            dt = tree.duration[c]
            descendant = result[c]
            stationary = log_sum(descendant)-log(q)
            survival = -model.death_rate*dt
            renewal = log_positive(-expm1(-model.decay_rate*dt))
            death = log_positive(-expm1(survival)) if absent else ZERO
            child_factors.append(tuple(
                log_add(
                    survival + log_add(-model.decay_rate*dt+x, renewal+stationary),
                    death,
                )
                for x in descendant
            ))
        result[v] = tuple(sum(f[a] for f in child_factors) for a in range(q))
    stationary = tuple(log_sum(x)-log(q) for x in result)
    return observed, stationary


def tail_mass(death_rate, duration, point_rate):
    return -expm1(-death_rate*duration)*point_rate/death_rate


def profile(model, columns, latest, block=None):
    """One unit of coordinate space, restricted to a track when block is supplied."""
    tree = model.tree
    unique = dict.fromkeys(columns)
    nothing = (GAP,)*len(tree.leaves)
    pruning_tables = {col:pruning(model,col,latest) for col in (*unique,nothing)}
    empty = pruning_tables[nothing][1]
    active = []
    if block is None:
        active.append((0,model.point_rate/model.death_rate))
        start = 1
        rate = model.point_rate
        scope = None
    else:
        start = block.edge
        rate = model.track_point_rate
        scope = tree.leaf_masks[start]
    for v in range(start,len(tree.parent)):
        if scope is not None and tree.leaf_masks[v] & scope != tree.leaf_masks[v]:
            continue
        # A birth can only reach the child if it follows the last shock on that edge.
        first_birth = block.time if block is not None and v == start else 0.
        surviving_interval = tree.duration[v]-max(first_birth,latest[v] or 0.)
        active.append((v,tail_mass(model.death_rate,surviving_interval,rate)))
    intensity = sum(weight * -expm1(min(0.,empty[v])) for v,weight in active)
    emission_logs = {}
    for col in unique:
        required, table = pruning_tables[col]
        emission_logs[col] = log_sum(
            log_positive(weight)+table[v]
            for v,weight in active if required & tree.leaf_masks[v] == required
        )
    cell = Cell(tuple(emission_logs[c] for c in columns),intensity)
    if block is None:
        return cell, None

    v = block.edge
    destroyed = latest[v] is not None and latest[v] >= block.time
    survival_to_v = ZERO if destroyed else -model.death_rate*(tree.duration[v]-block.time)
    atom_logs = []
    for col in columns:
        required, table = pruning_tables[col]
        atom_logs.append(
            survival_to_v+table[v] if tree.leaf_masks[v] & required == required else ZERO
        )
    available = exp(survival_to_v) * -expm1(min(0.,empty[v]))
    atom_empty = log1p(-available) if available < 1 else ZERO
    return cell, Atom(tuple(atom_logs),atom_empty)


def on_track(tree, block, edge, time):
    scope = tree.leaf_masks[block.edge]
    return (
        edge >= block.edge
        and tree.leaf_masks[edge] & scope == tree.leaf_masks[edge]
        and (edge != block.edge or time > block.time)
    )


def last_times(tree, shocks):
    latest = [None]*len(tree.parent)
    for shock in shocks:
        latest[shock.edge] = max(latest[shock.edge] or 0.,shock.time)
    return tuple(latest)


def coordinate_parts(model, columns, events):
    model.validate_events(events)
    model.check_columns(columns)
    blocks = {b.anchor:b for b in events.blocks}
    cuts = sorted({0.,1.,*blocks,*(s.left for s in events.shocks),*(s.right for s in events.shocks)})
    cache = {}

    def part_profile(shocks, block=None):
        latest = last_times(model.tree,shocks)
        key = latest,block
        if key not in cache:
            cache[key] = profile(model,columns,latest,block)
        return cache[key]

    for lower,upper in zip(cuts,cuts[1:]):
        active = tuple(s for s in events.shocks if s.left <= lower and upper <= s.right)
        cell,_ = part_profile(active)
        yield cell.scaled(upper-lower)
        if upper in blocks:
            block = blocks[upper]
            base = tuple(s for s in events.shocks if s.left < upper < s.right)
            positions = {i/(block.size+1) for i in range(1,block.size+1)}
            track = sorted({0.,1.,*positions,*(s.left for s in block.cuts),
                            *(s.right for s in block.cuts)})
            for lo,hi in zip(track,track[1:]):
                active = base+tuple(s for s in block.cuts if s.left <= lo and hi <= s.right)
                cell,_ = part_profile(active,block)
                yield cell.scaled(hi-lo)
                if hi in positions:
                    hits = base+tuple(s for s in block.cuts if s.left < hi < s.right)
                    _,atom = part_profile(hits,block)
                    yield atom


def ordered_log_likelihood(components, length):
    """Forward algorithm for ordered Poisson coordinates interleaved with finite atoms."""
    old = [0.] + [ZERO]*length
    log_factorial = [lgamma(n+1) for n in range(length+1)]
    for part in components:
        if isinstance(part, Atom):
            new = [x+part.log_empty_probability for x in old]
            for i in range(1,length+1):
                new[i] = log_add(new[i],old[i-1]+part.log_nonempty_probabilities[i-1])
        else:
            new = []
            for end in range(length+1):
                total = old[end]
                emission = 0.
                for start in range(end-1,-1,-1):
                    emission += part.log_intensities[start]
                    if emission == ZERO:
                        break
                    total = log_add(total,old[start]+emission-log_factorial[end-start])
                new.append(total-part.nonempty_mass)
        old = new
    return old[-1]


def log_likelihood(model, columns, events):
    columns = tuple(map(tuple,columns))
    return ordered_log_likelihood(coordinate_parts(model,columns,events),len(columns))


def prior_refresh(model, events, fraction, rng):
    """Prior-reversible thinning and replacement of a fraction of long-event marks."""
    if not 0 < fraction <= 1:
        raise ValueError("refresh fraction must be in (0,1]")
    offsets = model.tree.edge_offsets

    def locations(rate):
        if rate == 0:
            return
        position = rng.expovariate(rate)
        while position < offsets[-1]:
            v = bisect_right(offsets,position)
            time = position-offsets[v-1]
            if time > 0:
                yield v,time
            position += rng.expovariate(rate)

    shocks = [s for s in events.shocks if rng.random() >= fraction]
    blocks = [b for b in events.blocks if rng.random() >= fraction]
    for v,time in locations(model.shock_rate*fraction):
        a,b = sorted((rng.random(),rng.random()))
        if a < b:
            shocks.append(Shock(v,time,a,b))
    for v,time in locations(model.block_rate*fraction):
        if model.block_stop == 1:
            size = 2
        else:
            size = 2 + int(log1p(-rng.random())/log1p(-model.block_stop))
        anchor = rng.random()
        while anchor == 0 or any(x.anchor == anchor for x in blocks):
            anchor = rng.random()
        started = Block(v,time,anchor,size)
        cuts = []
        for edge,clock in locations(model.track_shock_rate):
            if on_track(model.tree,started,edge,clock):
                a,b = sorted((rng.random(),rng.random()))
                if a < b:
                    cuts.append(Shock(edge,clock,a,b))
        blocks.append(Block(v,time,anchor,size,tuple(cuts)))
    return Events(tuple(sorted(shocks,key=lambda s:(s.edge,s.time,s.left,s.right))),
                  tuple(sorted(blocks,key=lambda b:b.anchor)))


def proposal_count(columns):
    splits = sum((1<<sum(x != GAP for x in c))-2 for c in columns)
    merges = sum(all(x == GAP or y == GAP for x,y in zip(a,b))
                 for a,b in zip(columns,columns[1:]))
    return splits+merges


def rearrange_columns(columns, rank):
    """Decode one split or merge move; all moves preserve the ungapped rows."""
    for i,column in enumerate(columns):
        occupied = [j for j,x in enumerate(column) if x != GAP]
        choices = (1<<len(occupied))-2
        if rank < choices:
            selected = {j for bit,j in enumerate(occupied) if (rank+1) & (1<<bit)}
            first = tuple(x if j in selected else GAP for j,x in enumerate(column))
            second = tuple(GAP if j in selected else x for j,x in enumerate(column))
            return columns[:i]+(first,second)+columns[i+1:]
        rank -= choices
    for i,(a,b) in enumerate(zip(columns,columns[1:])):
        if all(x == GAP or y == GAP for x,y in zip(a,b)):
            if rank == 0:
                return columns[:i]+(tuple(y if x == GAP else x for x,y in zip(a,b)),)+columns[i+2:]
            rank -= 1
    raise ValueError("invalid move rank")


def singleton_alignment(rows):
    return tuple(tuple(x if i == j else GAP for j in range(len(rows)))
                 for i,row in enumerate(rows) for x in row)


def sample(model, columns, iterations, *, update_alignment=False, fraction=.25, seed=0):
    """Yield (ordered alignment, long-event configuration) under collapsed MH."""
    rng = Random(seed)
    columns = tuple(map(tuple,columns))
    events = Events()
    current = log_likelihood(model,columns,events)
    if not isfinite(current):
        raise ValueError("the supplied initial alignment must have positive no-long-event likelihood")
    for _ in range(iterations):
        if update_alignment and rng.random() < .5:
            forward = proposal_count(columns)
            if forward == 0:
                yield columns,events
                continue
            proposed_columns = rearrange_columns(columns,rng.randrange(forward))
            proposed_events = events
            ratio = log(forward)-log(proposal_count(proposed_columns))
        else:
            proposed_columns = columns
            proposed_events = prior_refresh(model,events,fraction,rng)
            ratio = 0.
        proposed = log_likelihood(model,proposed_columns,proposed_events)
        if log_positive(rng.random()) < min(0.,proposed-current+ratio):
            columns,events,current = proposed_columns,proposed_events,proposed
        yield columns,events
