"""Cover simple binary level-one subnetworks that can retain both hybrid arcs."""

from functools import cache

from level_one import Gall, decompose, labels, to_network
from network import Network


def restriction(net, leaves, removed=()):
    """Normalize a partial switching restricted to the specified labels."""
    leaves = set(leaves)
    if not leaves or not leaves <= net.leaves:
        raise ValueError("expected a nonempty subset of leaf labels")
    removed = set(removed)
    if any((u, v) not in net.arcs or len(net.parents[v]) != 2 for u, v in removed):
        raise ValueError("only incoming reticulation arcs can be removed")
    if len({v for _, v in removed}) != len(removed):
        raise ValueError("retain at least one parent at each reticulation")
    pending = list(leaves)
    reached, selected = set(leaves), set()
    while pending:
        child = pending.pop()
        for parent in net.parents[child]:
            arc = parent, child
            if arc in removed:
                continue
            selected.add(arc)
            if parent not in reached:
                reached.add(parent)
                pending.append(parent)
    return Network(net.root, frozenset(selected)).suppress()


def children(spec):
    if isinstance(spec, str):
        return ()
    return spec.blocks if isinstance(spec, Gall) else spec


def nonterminal_port(spec):
    if isinstance(spec, Gall):
        for arm in (spec.left, spec.right):
            if len(arm) >= 2:
                return arm[0], spec.hybrid
    for child in children(spec):
        witness = nonterminal_port(child)
        if witness is not None:
            return witness
    return None


def orchard_obstruction(net):
    """Return an uncovered two-leaf triangle, or None if all subnetworks are covered."""
    witness = nonterminal_port(decompose(net))
    if witness is None:
        return None
    ports = set(min(labels(child)) for child in witness)
    return restriction(net, ports)


def tree_child_obstruction(net):
    """Return a two-label subnetwork uncovered by any minimal tree-child sequence."""
    spec = decompose(net)
    obstruction = orchard_obstruction(net)
    if obstruction is not None:
        return obstruction

    def proper_gall(node):
        if isinstance(node, Gall):
            return node
        for child in children(node):
            below = proper_gall(child)
            if below is not None:
                return below
        return None

    for below in children(spec):
        gall = proper_gall(below)
        if gall is not None:
            x = min(labels(gall.hybrid))
            y = min(labels(spec) - labels(gall))
            leaf_pair = frozenset((x, y))
            return next(net.restrictions(leaf_pair))
    if isinstance(spec, Gall) and spec.left and spec.right:
        return restriction(net, {min(labels(spec.left[0])), min(labels(spec.hybrid))})
    return None


def simplify(net, moves):
    for pair in moves:
        net = net.pick(pair)
    return net


def block_sequences(block):
    if not block.arcs:
        yield ()
    else:
        for move in block.pairs:
            for rest in block_sequences(block.pick(move)):
                yield (move,) + rest


def common_covering_sequence(net, target):
    """Construct one minimal sequence preserving a common leaf for the given target.

    The reference must pass orchard_obstruction, and target must be a subnetwork.
    """
    spec = decompose(net)
    if nonterminal_port(spec) is not None:
        raise ValueError("reference has a gall with a nonterminal port")
    if not target.leaves <= net.leaves:
        raise ValueError("target labels must occur in the reference")

    def visit(node, requested):
        if isinstance(node, str):
            return (), node
        rows, representatives = [], []
        for child in children(node):
            subset = requested.leaves & labels(child) if requested is not None else set()
            local = restriction(requested, subset) if subset else None
            moves, representative = visit(child, local)
            rows.extend(moves)
            representatives.append(representative)
        collapsed = simplify(requested, rows) if requested is not None else None
        if isinstance(node, Gall):
            left = len(node.left)
            quotient = Gall(tuple(representatives[:left]), tuple(representatives[left:-1]),
                            representatives[-1])
        else:
            quotient = tuple(representatives)
        block = to_network(quotient)
        for moves in block_sequences(block):
            root, = simplify(block, moves).leaves
            final = simplify(collapsed, moves) if collapsed is not None else None
            if final is None or (not final.arcs and final.root == root):
                return tuple(rows) + moves, root
        raise ValueError("target is inconsistent with the reference's subnetwork decomposition")

    return visit(spec, target)


@cache
def survival_weight(spec):
    """Minimum cover with a common survivor at each occupied attachment."""
    if isinstance(spec, str):
        return 1
    if isinstance(spec, Gall):
        if len(spec.left) == len(spec.right) == 1:
            return diamond_cover_size(*(survival_weight(q) for q in spec.blocks))
        if len(spec.left) + len(spec.right) != 1:
            raise ValueError("a nonterminal gall port prevents finite coverage")
        side, hybrid = map(survival_weight, spec.blocks)
        return side * hybrid + hybrid
    x, y = map(survival_weight, spec)
    return max(x * y, x + y)


def diamond_cover_size(x, y, z):
    """Ordinary and survival minima for a diamond with these child weights."""
    if min(x, y, z) < 1:
        raise ValueError("expected positive portfolio sizes")
    extra = min(x, y) if z == 1 else int(x == y == 1)
    return x * y * z + z * max(x, y) + extra


def _size(spec, survival):
    if survival or isinstance(spec, str):
        return survival_weight(spec)
    if isinstance(spec, Gall) and len(spec.left) + len(spec.right) != 1:
        return survival_weight(spec)
    x, y = map(survival_weight, children(spec))
    return x * y


def optimal_size(net, *, survival=False):
    """Return the ordinary or survival optimum on a short-arm reference."""
    return _size(decompose(net), survival)


def diamond_cell(x, y, z, index):
    """Locate one row by index without storing a portfolio."""
    if not 0 <= index < diamond_cover_size(x, y, z):
        raise IndexError(index)
    if z == 1:
        if index < x * y:
            i, j = divmod(index, y)
            return i, j, 0, "R"
        q = index - x * y
        if q < x:
            return q, 0, 0, "P_A"
        return 0, q - x, 0, "P_B"
    if x == y == 1:
        if index == 0:
            return 0, 0, 0, "R"
        return 0, 0, (index - 1) // 2, "P_A" if index % 2 else "P_B"
    if x < y:
        j, i, k, mode = diamond_cell(y, x, z, index)
        return i, j, k, {"P_A": "P_B", "P_B": "P_A", "R": "R"}[mode]

    k, offset = divmod(index, x * y + x)
    shift = int(k > 0)
    if offset < x * y:
        i, j = divmod(offset, y)
        return i, j, k, "P_B" if (j + shift) % x == i else "R"
    i = offset - x * y
    j = (i - shift) % x
    return i, j if j < y else 0, k, "P_A"


def diamond_cells(x, y, z):
    """Iterate the local choices on the diamond grid."""
    for index in range(diamond_cover_size(x, y, z)):
        yield diamond_cell(x, y, z, index)


def _assemble(ports, indices):
    moves, reps = [], []
    for child, index in zip(ports, indices, strict=True):
        row, rep = _survival_row(child, index)
        moves.extend(row)
        reps.append(rep)
    return moves, reps


def diamond_turn(x, y, z, index):
    """Determine the surviving port A, B or H for a scheduled local row."""
    i, _, k, mode = diamond_cell(x, y, z, index)
    if mode == "R":
        return "A"
    active = x > 1 or y > 1 or k == 0
    if not active:
        return "H"
    if mode == "P_B":
        return "B"
    regular_at_i = z == 1 or y > 1 or x == 1 or i != int(k > 0)
    return "H" if regular_at_i else "A"


def _diamond_row(ports, index):
    weights = tuple(map(survival_weight, ports))
    i, j, k, mode = diamond_cell(*weights, index)
    turn = diamond_turn(*weights, index)
    moves, (a, b, h) = _assemble(ports, (i, j, k))
    if mode == "R":
        moves.extend(((h, a), (h, b), (b, a)))
    elif mode == "P_A":
        moves.extend(((h, a), (b, h), (a, h) if turn == "H" else (h, a)))
    else:
        moves.extend(((h, b), (a, h), (b, h) if turn == "H" else (h, b)))
    return moves, {"A": a, "B": b, "H": h}[turn]


def _survival_row(node, index):
    if isinstance(node, str):
        return (), node
    ports = children(node)
    if len(ports) == 3:
        return _diamond_row(ports, index)
    first, second = map(survival_weight, ports)
    mixed = first * second
    i, j = divmod(index, second)
    if isinstance(node, Gall):
        if index >= mixed:
            i, j = 0, index - mixed
        moves, (a, h) = _assemble(ports, (i, j))
        moves.append((h, a))
        if index < mixed:
            return moves + [(h, a)], a
        return moves + [(a, h)], h

    if first == 1 or second == 1:
        left_wins = index < first
        i, j = (index, 0) if left_wins else (0, index - first)
    else:
        left_wins = (i == 0) == (j == 0)
    moves, (a, b) = _assemble(ports, (i, j))
    if left_wins:
        return moves + [(b, a)], a
    return moves + [(a, b)], b


def optimal_portfolio(net, *, survival=False):
    """Stream an optimal cover on the domain of optimal_size."""
    spec = decompose(net)
    count = _size(spec, survival)
    ports = children(spec)
    if survival or len(ports) != 2:
        for index in range(count):
            yield tuple(_survival_row(spec, index)[0])
        return
    width = survival_weight(ports[1])
    for index in range(count):
        moves, (a, b) = _assemble(ports, divmod(index, width))
        moves.append((b, a))
        if isinstance(spec, Gall):
            moves.append((b, a))
        yield tuple(moves)
