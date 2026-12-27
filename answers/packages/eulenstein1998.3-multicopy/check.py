"""Compare gene-edge loss counts with species-clade annotations on small binary trees."""
from functools import cache
from itertools import product


@cache
def shapes(start, stop):
    """Plane binary trees on consecutive leaf occurrences, in left-to-right order."""
    if stop - start == 1:
        return (start,)
    return tuple(
        (left, right)
        for middle in range(start + 1, stop)
        for left in shapes(start, middle)
        for right in shapes(middle, stop)
    )


def clades(tree):
    if isinstance(tree, int):
        return [frozenset([tree])], {}
    first, left = clades(tree[0])
    second, right = clades(tree[1])
    parent = first[-1] | second[-1]
    return first + second + [parent], left | right | {parent: (first[-1], second[-1])}


def check_trees(species_count, gene_count):
    count = 0
    for species_tree in shapes(0, species_count):
        species, splits = clades(species_tree)
        depth = {s: sum(s < t for t in species) for s in species}
        image = {}
        for s in species:
            for t in species:
                image[s, t] = next(u for u in species if s <= u and t <= u)
        for gene_tree in shapes(0, gene_count):
            genes, children = clades(gene_tree)
            for labels in product(range(species_count), repeat=gene_count):
                support = {g: {labels[i] for i in g} for g in genes}
                root_support = support[genes[-1]]
                host = {}
                losses = intermediates = one_sided = duplications = path_total = 0
                crossings = frontier = 0
                for g in genes:
                    if g not in children:
                        host[g] = frozenset(support[g])
                        continue
                    a, b = children[g]
                    parent = host[g] = image[host[a], host[b]]
                    distances = [depth[host[k]] - depth[parent] for k in (a, b)]
                    path_total += sum(distances)
                    equal = distances.count(0)
                    losses += sum(distances) - 2 * (equal == 0)
                    intermediates += sum(max(d - 1, 0) for d in distances)
                    one_sided += equal == 1
                    duplications += equal > 0
                    if equal:
                        for s, sides in splits.items():
                            if s <= parent and s & support[a] and s & support[b]:
                                crossings += 1
                                frontier += sum(
                                    not (side & support[a] and side & support[b])
                                    for side in sides
                                )
                origin = host[genes[-1]]
                # Replay the clade predicates in Lean independently of the
                # distance and LCA calculations above.
                gene_forks = [(support[g], support[a], support[b])
                              for g, (a, b) in children.items()]
                formal_paths = formal_dups = formal_crossings = 0
                for s in (clade for clade in species if clade <= origin):
                    daughters = splits.get(s, ())
                    for whole, left, right in gene_forks:
                        if not whole <= s:
                            formal_paths += int(left <= s) + int(right <= s)
                        at_s = whole <= s and not any(whole <= side for side in daughters)
                        dup_at_s = at_s and (
                            not any(left <= side for side in daughters)
                            or not any(right <= side for side in daughters)
                        )
                        formal_dups += dup_at_s
                        if daughters and (dup_at_s or (
                            not whole <= s and left & s and right & s
                        )):
                            formal_crossings += 1
                assert (formal_paths, formal_dups, formal_crossings) == (
                    path_total, duplications, crossings
                )
                empty_siblings = sum(
                    bool(a & root_support) != bool(b & root_support)
                    for s, (a, b) in splits.items() if s <= origin
                )
                extra_copies = gene_count - len(root_support)
                assert losses == intermediates + one_sided
                assert losses == crossings + duplications - extra_copies + empty_siblings
                assert losses == frontier + empty_siblings
                count += 1
    return count


if __name__ == "__main__":
    checked = sum(check_trees(s, g) for s in range(1, 5) for g in range(1, 6))
    print(f"Checked {checked} species-tree, gene-tree and leaf-map combinations.")
