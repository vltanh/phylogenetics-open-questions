"""Independent exact check of the two binary PLR witnesses (standard library only)."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Tree:
    gene: int | None = None
    event: str = "dup"
    left: "Tree | None" = None
    right: "Tree | None" = None

    @property
    def leaves(self):
        return frozenset([self.gene]) if self.gene is not None else self.left.leaves | self.right.leaves

    @property
    def nodes(self):
        return [self] if self.gene is not None else [self] + self.left.nodes + self.right.nodes


def leaf(i):
    return Tree(gene=i, event="extant")


def fork(a, b, event="dup"):
    return Tree(event=event, left=a, right=b)


def lcp(a, b):
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]:
        k += 1
    return a[:k]


def species(t, sigma):
    return sigma[t.gene] if t.gene is not None else lcp(species(t.left, sigma), species(t.right, sigma))


def correspondence(a, b):
    if b.gene is not None:
        return b
    if a.leaves <= b.left.leaves:
        return correspondence(a, b.left)
    if a.leaves <= b.right.leaves:
        return correspondence(a, b.right)
    return b


def costs(a, b, sigma):
    path = label = 0
    for x in a.nodes:
        y = correspondence(x, b)
        assert x.leaves <= y.leaves
        assert all(y.leaves <= z.leaves for z in b.nodes if x.leaves <= z.leaves)
        u, v = species(x, sigma), species(y, sigma)
        path += len(u) + len(v) - 2 * len(lcp(u, v))
        label += x.event != y.event
    return path, label


def check_tree(t, sigma, species_leaves):
    all_leaves = [x.gene for x in t.nodes if x.gene is not None]
    assert len(all_leaves) == len(set(all_leaves))
    assert {sigma[x] for x in all_leaves} == set(species_leaves)
    for x in t.nodes:
        s = species(x, sigma)
        assert any(q[:len(s)] == s for q in species_leaves)
        if x.gene is not None:
            assert s in species_leaves
        elif x.event == "spec":
            a, b = species(x.left, sigma), species(x.right, sigma)
            assert len(a) > len(s) and len(b) > len(s)
            assert a[len(s)] != b[len(s)]


def main():
    a1, b1, a2, b2, c = map(leaf, range(5))
    balanced = fork(fork(a1, b1), fork(a2, b2))
    comb = fork(fork(fork(a1, b1), a2), b2)
    label_third = fork(fork(a1, b1, "spec"), fork(a2, b2, "spec"))
    label_sigma = {0: (0,), 1: (1,), 2: (0,), 3: (1,)}
    label = balanced, comb, label_third
    positive_label = balanced, fork(fork(fork(a1, b1, "spec"), a2), b2), label_third
    path = fork(comb, c), fork(balanced, c), fork(fork(a1, b1), fork(fork(a2, b2), c))
    positive_path = (fork(a1, fork(b1, fork(fork(a2, b2), c))),
        fork(a1, fork(fork(b1, fork(a2, b2)), c)),
        fork(a1, fork(fork(fork(b1, b2), a2), c)))
    path_sigma = {0: (0, 0), 1: (0, 1), 2: (0, 0), 3: (0, 1), 4: (1,)}
    def shift(t, k):
        return leaf(t.gene + k) if t.gene is not None else fork(shift(t.left,k),shift(t.right,k),t.event)
    compact = (positive_path[0], positive_path[1], fork(a1, fork(fork(fork(b1,b2),a2),c,"spec")))
    uniform = tuple(fork(x,shift(y,4),"spec") for x,y in zip(positive_label,positive_path))
    uniform_sigma = {**{k:(0,)+v for k,v in label_sigma.items()}, **{k+4:(1,)+v for k,v in path_sigma.items()}}
    for name, trees, sigma, want in [
        ("compact", compact, path_sigma, {(0,1):(1,0), (1,2):(1,2), (0,2):(3,3)}),
        ("uniform", uniform, uniform_sigma, {(0,1):(1,2), (1,2):(1,1), (0,2):(3,4)}),
        ("positive_label", positive_label, label_sigma, {(0,1):(0,2), (1,2):(0,1), (0,2):(0,4)}),
        ("positive_path", positive_path, path_sigma, {(0,1):(1,0), (1,2):(1,0), (0,2):(3,0)}),
        ("label", label, label_sigma, {(0, 1): (0, 0), (1, 2): (0, 3), (0, 2): (0, 4)}),
        ("path", path, path_sigma, {(0, 1): (0, 0), (1, 2): (1, 0), (0, 2): (2, 0)}),
    ]:
        for t in trees:
            check_tree(t, sigma, set(sigma.values()))
        for (i, j), expected in want.items():
            forward, reverse = costs(trees[i], trees[j], sigma), costs(trees[j], trees[i], sigma)
            actual = tuple(x + y for x, y in zip(forward, reverse))
            assert actual == expected, (name, i, j, actual, expected)
            print(name, i + 1, j + 1, "forward", forward, "reverse", reverse, "total", actual)


if __name__ == "__main__":
    main()
