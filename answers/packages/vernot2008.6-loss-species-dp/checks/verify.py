"""Finite tests with direct LCA scoring and the literal, exponential PCC recurrence."""

from functools import lru_cache
from itertools import product
from random import Random

from solve import compile_gene, infer, local_loss


def subsets(elements):
    for flags in product((False, True), repeat=len(elements)):
        yield frozenset(x for x, take in zip(elements, flags) if take)


def tree_key(node):
    return (0, node) if isinstance(node, str) else (1, tuple(map(tree_key, node)))


def place(leaf, tree):
    """Insert a new leaf at a vertex or between the vertex and its parent."""
    def ordered(parts):
        return tuple(sorted(parts, key=tree_key))

    yield ordered((leaf, tree))
    if not isinstance(tree, str):
        yield ordered((leaf, *tree))
        for i, child in enumerate(tree):
            for replacement in place(leaf, child):
                yield ordered((*tree[:i], replacement, *tree[i + 1:]))


def all_species_trees(taxa):
    trees = {taxa[0]}
    for x in taxa[1:]:
        trees = {other for tree in trees for other in place(x, tree)}
    return sorted(trees, key=tree_key)


def clades(tree):
    if isinstance(tree, str):
        return frozenset((tree,)), {}
    children = [clades(c) for c in tree]
    root = frozenset.union(*(s for s, _ in children))
    hierarchy = {root: tuple(s for s, _ in children)}
    for _, sub in children:
        hierarchy.update(sub)
    return root, hierarchy


def source_score(tree, species, gene):
    names = {1 << i: x for i, x in enumerate(species)}
    support = [frozenset(x for bit, x in names.items() if bit & s) for s in gene.support]
    _, hierarchy = clades(tree)
    ancestor = {child: parent for parent, children in hierarchy.items() for child in children}
    vertices = set(ancestor) | set(hierarchy)
    if not vertices:
        return 0, 0
    mapping = [min((clade for clade in vertices if s <= clade), key=len) for s in support]

    def hit(at, item):
        return frozenset(c for c in hierarchy[at] if c & support[item])

    fixed = 0
    for v, parent in enumerate(gene.parent):
        if parent is None:
            continue
        sp, sg = mapping[parent], mapping[v]
        if sp != sg:
            cur = sg
            while ancestor[cur] != sp:
                fixed += 1
                cur = ancestor[cur]
        if len(hierarchy.get(sp, ())) != 2:
            continue
        left, right = gene.children[parent]
        if hit(sp, left) & hit(sp, right):
            fixed += int(bool(hit(sp, parent) - hit(sp, v)))

    ambiguous = 0
    for index, at in enumerate(mapping):
        if len(hierarchy.get(at, ())) < 3:
            continue
        parent = gene.parent[index]
        if parent is not None and mapping[parent] == at:
            continue

        @lru_cache(None)
        def gamma(v, incoming):
            if mapping[v] != at:
                return int(bool(incoming))
            left, right = gene.children[v]
            ls, rs = hit(at, left), hit(at, right)
            if ls & rs:
                return min(
                    int(retained != incoming)
                    + gamma(left, (retained | rs) - ls)
                    + gamma(right, (retained | ls) - rs)
                    for retained in subsets(incoming)
                )
            return min(
                int(retained != incoming)
                + gamma(left, sent_left)
                + gamma(right, retained - sent_left)
                for retained in subsets(incoming)
                for sent_left in subsets(retained)
            )

        ambiguous += gamma(index, frozenset(hierarchy[at]) - hit(at, index))
    return fixed, ambiguous


def mask_group(clade, names):
    return sum(names[x] for x in clade)


def decomposed_score(tree, names, gene):
    _, hierarchy = clades(tree)
    return sum(
        local_loss(gene, mask_group(clade, names), tuple(mask_group(c, names) for c in children))
        for clade, children in hierarchy.items()
    )


def full_dp_check(taxa, genes, candidates, **constraints):
    names = {x: 1 << i for i, x in enumerate(taxa)}
    compiled = [compile_gene(g, names) for g in genes]
    allowed = constraints.get("allowed_clades")
    allowed = {frozenset(s) for s in allowed} if allowed is not None else None
    mandated = {frozenset(s) for s in constraints.get("required_clades", ())}
    score_bag = {}
    for tree in candidates:
        root, hierarchy = clades(tree)
        if allowed is not None and not set(hierarchy) - {root} <= allowed:
            continue
        if not mandated <= set(hierarchy) | {frozenset((a,)) for a in taxa}:
            continue
        if max(map(len, hierarchy.values()), default=1) > constraints.get("max_degree", len(taxa)):
            continue
        score_bag[tree] = sum(sum(source_score(tree, taxa, gene)) for gene in compiled)
    answer = infer(taxa, genes, **constraints)
    if not score_bag:
        assert answer == {"minimum_losses": None, "species_tree": None, "optimal_trees": 0}
        return
    optimum = min(score_bag.values())
    assert answer["minimum_losses"] == optimum, (taxa, genes, constraints, answer)
    assert answer["optimal_trees"] == sum(v == optimum for v in score_bag.values())
    assert sum(sum(source_score(answer["species_tree"], taxa, g)) for g in compiled) == optimum


def random_gene(labels, rng):
    pending = list(labels)
    while len(pending) > 1:
        left = pending.pop(rng.randrange(len(pending)))
        right = pending.pop(rng.randrange(len(pending)))
        pending.append([left, right])
    return pending[0]


def verify():
    rng = Random(821698)
    local_checks, star_comparisons, dp_checks = 0, 0, 0
    for n, trials in ((2, 10), (3, 72), (4, 64), (5, 32)):
        taxa = tuple("ABCDE"[:n])
        names = {x: 1 << i for i, x in enumerate(taxa)}
        trees = all_species_trees(taxa)
        assert len(trees) == {2: 1, 3: 4, 4: 26, 5: 236}[n]
        families = []
        for i in range(trials):
            samples = taxa if i % 2 else rng.sample(taxa, rng.randrange(1, n + 1))
            tails = rng.choices(samples, k=rng.randrange(6))
            g = random_gene([*samples, *tails], rng)
            families.append(g)
            gene = compile_gene(g, names)
            present = {x for x in taxa if gene.support[-1] & names[x]}
            star = sum(source_score(taxa, taxa, gene))
            for tree in trees:
                direct = sum(source_score(tree, taxa, gene))
                root, hierarchy = clades(tree)
                assert direct == decomposed_score(tree, names, gene), (g, tree, direct)
                local_checks += 1
                root_split = any(present <= child for child in hierarchy[root])
                extra = int(len(present) >= 2 and root_split)
                assert star <= direct + extra, (g, tree, star, direct, extra)
                star_comparisons += 1
        for _ in range(8):
            gs = rng.sample(families, 4)
            constraints = [
                {},
                {"max_degree": 2},
                {"required_clades": [taxa[:2]]},
                {"allowed_clades": [taxa[:2], taxa[1:3]], "max_degree": 3},
                {"required_clades": [taxa[:2], taxa[1:3]]},
            ]
            for constraint in constraints:
                full_dp_check(taxa, gs, trees, **constraint)
                dp_checks += 1
    taxa = ("A", "B", "C", "D")
    trees = all_species_trees(taxa)
    full_dp_check(taxa, [["A", "B"], ["C", "D"]], trees)
    assert infer(taxa, [["A", "B"], ["C", "D"]])["minimum_losses"] == 0
    assert infer(taxa, [[["A", "B"], ["C", "D"]]])["minimum_losses"] == 0
    print(f"{local_checks} direct/decomposed score comparisons; {star_comparisons} star comparisons.")
    print(f"{dp_checks + 1} exact search checks against all candidate trees.")


if __name__ == "__main__":
    verify()
