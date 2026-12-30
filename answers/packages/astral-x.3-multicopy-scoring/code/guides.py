"""Construct complete species guides and the ASTRAL-X local transition graph."""

import re
import subprocess
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

from tagged import parse


def universe(genes):
    taxa = tuple(sorted(set().union(*(tree.species for tree in genes))))
    if len(taxa) < 4:
        raise ValueError("Need at least four species across the families")
    return taxa


def encode(labels, indices):
    if isinstance(labels, str):
        raise TypeError("A cluster must be a collection of species labels")
    mask = 0
    for name in labels:
        if name not in indices:
            raise ValueError(f"Unknown species {name!r}")
        bit = 1 << indices[name]
        if mask & bit:
            raise ValueError("Repeated species in a cluster")
        mask |= bit
    return mask


def caterpillar(ids):
    tree = None
    for i in reversed(ids):
        tree = i if tree is None else (i, tree)
    return tree


def guide(gene, node, limit, indices):
    """Retain one copy per species in the target subtree, then attach missing taxa."""
    keep = {}
    for j in range(node, limit):
        name = gene.labels[j]
        if name is not None:
            keep.setdefault(name, j)
    selected = set(keep.values())
    parts = {}
    for j in range(limit - 1, node - 1, -1):
        if not gene.children[j]:
            parts[j] = indices[gene.labels[j]] if j in selected else None
        else:
            left, right = gene.children[j]
            a, b = parts.pop(left), parts.pop(right)
            parts[j] = b if a is None else (a if b is None else (a, b))
    missing = [idx for name, idx in indices.items() if name not in keep]
    return (parts[node], caterpillar(missing)) if missing else parts[node]


def make_guides(genes, taxa):
    """Each observed speciation contributes its split, including incomplete loci."""
    indices = {name: i for i, name in enumerate(taxa)}
    for gene in genes:
        stop = list(range(1, len(gene.children) + 1))
        for node in range(len(stop) - 1, -1, -1):
            if gene.children[node]:
                stop[node] = stop[gene.children[node][1]]
        yield guide(gene, 0, stop[0], indices)
        for u in range(1, len(stop)):
            if gene.tags[u] == "S":
                yield guide(gene, u, stop[u], indices)


def guide_tokens(tree):
    todo = [tree]
    while todo:
        node = todo.pop()
        if isinstance(node, tuple):
            a, b = node
            todo.extend([")", b, ",", a, "("])
        else:
            yield node


def local_graph(genes, taxa):
    """Enumerate the guide splits and both orientations around internal vertices."""
    full = (1 << len(taxa)) - 1
    guides, graph = [], set()
    for tree in make_guides(genes, taxa):
        pieces, masks = [], []
        for item in guide_tokens(tree):
            if isinstance(item, int):
                pieces.append(f"t{item}")
                masks.append(1 << item)
                continue
            pieces.append(item)
            if item == ")":
                b, a = masks.pop(), masks.pop()
                if a & b:
                    raise ValueError("Duplicate species in a guide")
                masks.append(a | b)
                graph.add(tuple(sorted((a, b))))
                other = full ^ (a | b)
                if other:
                    graph.add(tuple(sorted((a, other))))
                    graph.add(tuple(sorted((b, other))))
        if masks != [full]:
            raise ValueError("Incomplete guide")
        guides.append("".join(pieces) + ";")
    return guides, graph


def transition_table(genes, taxa, graph):
    full = (1 << len(taxa)) - 1

    @cache
    def value(parts):
        colors = {
            name: next(j for j, side in enumerate(parts) if side & (1 << i))
            for i, name in enumerate(taxa)
        }
        return sum(gene.weight(colors) for gene in genes)

    result = {}
    for a, b in graph:
        if not (0 < a < b <= full and not a & b):
            raise ValueError("Each transition needs disjoint nonempty sides")
        result[a, b] = value(tuple(sorted((a, b, full ^ (a | b)))))
    return result


def solve(taxa, weights):
    """Skip unreachable splits. A nonsingleton must have an admissible split."""
    full = (1 << len(taxa)) - 1
    scores = {1 << i: 0 for i in range(len(taxa))}
    decisions = {}
    for a, b in sorted(weights, key=lambda ab: ((ab[0] | ab[1]).bit_count(), ab)):
        if a not in scores or b not in scores:
            continue
        value = scores[a] + scores[b] + weights[a, b]
        if value > scores.get(a | b, -1):
            scores[a | b] = value
            decisions[a | b] = a, b
    if full not in decisions:
        raise ValueError("The transition graph has no complete decomposition")
    pieces, todo = [], [full]
    while todo:
        part = todo.pop()
        if isinstance(part, str):
            pieces.append(part)
        elif part in decisions:
            a, b = decisions[part]
            todo.extend([")", b, ",", a, "("])
        else:
            pieces.append(taxa[part.bit_length() - 1])
    return scores[full], "".join(pieces) + ";"


def solve_local(genes):
    taxa = universe(genes)
    _, graph = local_graph(genes, taxa)
    return solve(taxa, transition_table(genes, taxa, graph))


def solve_transitions(genes, records):
    taxa = universe(genes)
    ids = {name: i for i, name in enumerate(taxa)}
    graph = {tuple(sorted((encode(a, ids), encode(b, ids)))) for a, b in records}
    return solve(taxa, transition_table(genes, taxa, graph))


def validate_native(raw, taxa, weights):
    """Check every chosen transition and reconstruct the unscaled objective."""
    children, labels, _ = parse(raw, tagged=False)
    leaf_bits = {f"t{i}": 1 << i for i in range(len(taxa))}
    masks = [0] * len(children)
    total = 0
    for u in range(len(masks) - 1, -1, -1):
        if not children[u]:
            masks[u] = leaf_bits[labels[u]]
            continue
        a, b = sorted(masks[j] for j in children[u])
        if (a, b) not in weights:
            raise ValueError("The returned tree uses a split outside the guide graph")
        total += weights[a, b]
        masks[u] = a | b
    if masks[0] != (1 << len(taxa)) - 1:
        raise ValueError("Incomplete native solution")
    return total, re.sub(r"t([0-9]+)", lambda m: taxa[int(m[1])], raw)


def solve_native(genes, classpath, scratch):
    """Run ASTRAL-X on the generated guides and externally scored local transitions."""
    taxa = universe(genes)
    guides, graph = local_graph(genes, taxa)
    weights = transition_table(genes, taxa, graph)
    with TemporaryDirectory(dir=scratch, prefix="multicopy.") as folder:
        path = Path(folder)
        trees, table = path / "guides.nwk", path / "weights.tsv"
        trees.write_text("\n".join(guides) + "\n", encoding="ascii")
        with table.open("w", encoding="ascii") as stream:
            for (a, b), value in sorted(weights.items()):
                stream.write(f"{a:x}\t{b:x}\t{value}\n")
        process = subprocess.run(
            [
                "java",
                "-XX:-UsePerfData",
                f"-Djava.io.tmpdir={path}",
                "-cp",
                str(classpath),
                "MulticopyBridge",
                str(trees),
                str(table),
            ],
            check=False,
            text=True,
            capture_output=True,
        )
    if process.returncode:
        raise ValueError("ASTRAL-X failed\n" + (process.stderr or process.stdout)[-1500:])
    lines = [s for s in process.stdout.splitlines() if s.startswith("TAGGED_RESULT\t")]
    if len(lines) != 1:
        raise ValueError("Expected one native result")
    _, score, tree = lines[0].split("\t")
    computed, decoded = validate_native(tree, taxa, weights)
    if int(score) != computed:
        raise ValueError("The native score and traceback disagree")
    return computed, decoded
