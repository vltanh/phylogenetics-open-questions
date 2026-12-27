"""Character certificates for a known terminal vertex in Willson's model."""

import argparse
from itertools import combinations
import json
import sys


def observed_calls(genomes, target, pool=None):
    """A superset of attachments when all actual parents are in the sampled pool."""
    gen = {name: set(state) for name, state in genomes.items()}
    if target not in gen:
        raise ValueError("The target must have an observed genome")
    candidates = sorted(set(gen) - {target} if pool is None else set(pool))
    if target in candidates or any(name not in gen for name in candidates):
        raise ValueError("Each candidate parent must be a sampled vertex distinct from the target")
    present = gen[target]
    sharing = {site: {name for name in gen if name != target and site in gen[name]}
               for site in present}
    private = {site for site, others in sharing.items() if not others}
    inherited = present - private
    anchors = set()
    forced = set()
    for others in sharing.values():
        if len(others) == 1:
            anchors.update(others)
        eligible = others.intersection(candidates)
        if len(eligible) == 1:
            forced.update(eligible)
    coverage = {name: inherited & gen[name] for name in candidates}
    single = [name for name in candidates if private and gen[name] == inherited]
    pairs = [(a, b) for a, b in combinations(candidates, 2)
             if coverage[a] | coverage[b] == inherited]
    return {
        "private_sites": sorted(private),
        "pair_support_neighbors": sorted(anchors),
        "forced_parent_labels_under_pool_promise": sorted(forced),
        "normal_candidates": single,
        "hybrid_candidates": pairs,
    }


def exact_attachments(backbone_genomes, arcs, target, target_genome, pool=None):
    """Enumerate feasible insertions into a supplied, valid SH backbone."""
    if target in backbone_genomes:
        raise ValueError("The new terminal label cannot already be present")
    old = {v: set(g) for v, g in backbone_genomes.items()}
    parents = {v: [] for v in old}
    children = {v: [] for v in old}
    for a, b in arcs:
        parents[b].append(a)
        children[a].append(b)
    result = observed_calls({**old, target: target_genome}, target, pool)
    origin = {v: old[v].difference(*(old[p] for p in parents[v])) for v in old}
    present = set(target_genome)

    def descendants(start):
        reached, pending = set(), [start]
        while pending:
            node = pending.pop()
            for child in children[node]:
                if child not in reached:
                    reached.add(child)
                    pending.append(child)
        return reached

    pairs = result["hybrid_candidates"]
    candidate_vertices = {v for pair in pairs for v in pair}
    reach = {v: descendants(v) for v in candidate_vertices}
    result["hybrid_candidates"] = [
        (a, b) for a, b in pairs
        if b not in reach[a] and a not in reach[b] and origin[a] | origin[b] <= present
    ]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON instance (defaults to standard input)")
    args = parser.parse_args()
    if args.input is None:
        data = json.load(sys.stdin)
    else:
        with open(args.input, encoding="utf-8") as stream:
            data = json.load(stream)
    print(json.dumps(
        exact_attachments(**data) if "backbone_genomes" in data else observed_calls(**data),
        indent=2
    ))


if __name__ == "__main__":
    main()
