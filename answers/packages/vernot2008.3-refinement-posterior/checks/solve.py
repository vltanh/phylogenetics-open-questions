"""Exact posterior on one shared binary refinement of a species polytomy."""

import argparse
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from math import comb, lcm, prod
import json
from random import Random
import sys


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def splits(mask):
    first = mask & -mask
    for right in submasks(mask ^ first):
        yield mask ^ right, right


def probability(value):
    result = Fraction(value)
    if not 0 <= result <= 1:
        raise ValueError("Observation probabilities and event weights must lie in [0, 1]")
    return result


@dataclass(frozen=True)
class Event:
    left: int
    right: int
    like_dup: Fraction
    like_sort: Fraction

    @property
    def union(self):
        return self.left | self.right

    def anchored(self, both, right):
        return self.union & both == self.union and bool(self.union & right) and bool(
            self.union & (both ^ right)
        )

    def sorted_here(self, left, right):
        return ((self.left & left == self.left and self.right & right == self.right)
                or (self.left & right == self.left and self.right & left == self.right))


@dataclass(frozen=True)
class Gene:
    masks: tuple
    children: tuple
    parents: tuple


def compile_gene(tree, child_bits, exterior):
    masks, children, parents = [], [], []

    def visit(node):
        if isinstance(node, list):
            if len(node) != 2:
                raise ValueError("Every gene fork must have exactly two children")
            left, right = map(visit, node)
            mask = masks[left] | masks[right]
            pair = (left, right)
        else:
            if node is None:
                mask = exterior
            elif node in child_bits:
                mask = child_bits[node]
            else:
                raise ValueError(f"Unknown child label {node!r}")
            pair = None
        ident = len(masks)
        masks.append(mask)
        children.append(pair)
        parents.append(None)
        if pair is not None:
            for i in pair:
                parents[i] = ident
        return ident

    visit(tree)
    return Gene(tuple(masks), tuple(children), tuple(parents))


def inside(part, support):
    return part & support == support


def binary_event_cost(left, right, gene):
    """Local contributions at a refined binary species vertex."""
    both = left | right
    dups = losses = 0
    for index, (mask, pair, parent) in enumerate(zip(gene.masks, gene.children, gene.parents)):
        if not inside(both, mask):
            continue
        if inside(left, mask) or inside(right, mask):
            losses += int(parent is not None and not inside(both, gene.masks[parent]))
        else:
            i, j = pair
            lm, rm = gene.masks[i], gene.masks[j]
            if (lm & left and rm & left) or (lm & right and rm & right):
                dups += 1
                losses += int(inside(left, lm) or inside(right, lm))
                losses += int(inside(left, rm) or inside(right, rm))
    return dups, losses


class Posterior:
    def __init__(self, children, events=(), projected_genes=(), model="PDA",
                 duplication_weight=1, loss_weight=1):
        if (len(children) < 2 or any(not isinstance(label, str) for label in children)
                or len(set(children)) != len(children)):
            raise ValueError("Supply at least two distinct string child labels")
        if model not in ("PDA", "YHK"):
            raise ValueError("Choose PDA or YHK")
        self.names = {1 << i: name for i, name in enumerate(children)}
        bit_of = {name: bit for bit, name in self.names.items()}
        self.full = (1 << len(children)) - 1
        self.model = model
        self.scale_dup = probability(duplication_weight)
        self.scale_loss = probability(loss_weight)

        def pack(labels):
            mask = 0
            for label in labels:
                if label not in bit_of:
                    raise ValueError(f"Unknown child label {label!r}")
                mask |= bit_of[label]
            if not mask:
                raise ValueError("Each daughter must occupy at least one child lineage")
            return mask

        self.events = [
            Event(pack(e["left"]), pack(e["right"]), probability(e.get("like_dup", 1)),
                  probability(e.get("like_sort", 1)))
            for e in events
        ]
        self.genes = [compile_gene(g, bit_of, self.full + 1) for g in projected_genes]
        self.z = [Fraction(0)] * (self.full + 1)
        # An event confined to one child is a deterministic duplication.
        for bit in self.names:
            self.z[bit] = prod(e.like_dup for e in self.events if e.union == bit)
        # Every strict submask is numerically smaller.
        for mask in range(1, self.full + 1):
            if mask not in self.names:
                self.z[mask] = sum(
                    mass * self.z[left] * self.z[right]
                    for left, right, mass, _ in self.transitions(mask)
                )

    def transitions(self, mask):
        """Yield both unordered parts, their unnormalized mass, and resolved speciation calls."""
        eligible = [(i, e) for i, e in enumerate(self.events) if inside(mask, e.union)]
        for left, right in splits(mask):
            mass = (Fraction(1) if self.model == "PDA"
                    else Fraction(comb(mask.bit_count() - 2, left.bit_count() - 1)))
            sorted_events = []
            for i, event in eligible:
                if not event.anchored(mask, right):
                    continue
                if event.sorted_here(left, right):
                    sorted_events.append(i)
                    mass *= event.like_sort
                else:
                    mass *= event.like_dup
            if not mass:
                continue
            if self.scale_dup != 1 or self.scale_loss != 1:
                for gene in self.genes:
                    dups, losses = binary_event_cost(left, right, gene)
                    mass *= self.scale_dup ** dups * self.scale_loss ** losses
            if mass:
                yield left, right, mass, sorted_events

    @property
    def normalizer(self):
        return self.z[self.full]

    def prior_normalizer(self):
        count = self.full.bit_count()
        if self.model == "PDA":
            return prod(range(1, 2 * count - 2, 2))
        return prod(comb(i, 2) for i in range(2, count + 1))

    def sorting_marginals(self):
        if not self.normalizer:
            return None
        outside = [Fraction(0)] * (self.full + 1)
        outside[self.full] = Fraction(1)
        numerators = [Fraction(0)] * len(self.events)
        for mask in range(self.full, 0, -1):
            if not outside[mask] or mask in self.names:
                continue
            for left, right, factor, sorted_events in self.transitions(mask):
                prefix = outside[mask] * factor
                outside[left] += prefix * self.z[right]
                outside[right] += prefix * self.z[left]
                term = prefix * self.z[left] * self.z[right]
                for i in sorted_events:
                    numerators[i] += term
        return [v / self.normalizer for v in numerators]

    def sample(self, rng):
        if not self.normalizer:
            raise ValueError("The supplied evidence has zero probability")

        def draw(mask):
            if mask in self.names:
                return self.names[mask]
            weighted = []
            for left, right, factor, _ in self.transitions(mask):
                value = factor * self.z[left] * self.z[right]
                if value:
                    weighted.append((left, right, value))
            denominator = lcm(*(value.denominator for _, _, value in weighted))
            weights = [int(value * denominator) for _, _, value in weighted]
            selector = rng.randrange(sum(weights))
            for (left, right, _), weight in zip(weighted, weights):
                if selector < weight:
                    return [draw(left), draw(right)]
                selector -= weight
            raise AssertionError("Invalid exact mass draw")

        return draw(self.full)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON instance (defaults to standard input)")
    parser.add_argument("--sample", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    cli = parser.parse_args()
    if cli.sample < 0:
        parser.error("The sample count cannot be negative")
    if cli.input is None:
        data = json.load(sys.stdin, parse_float=Decimal)
    else:
        with open(cli.input, encoding="utf-8") as stream:
            data = json.load(stream, parse_float=Decimal)
    posterior = Posterior(**data)
    marginal = posterior.sorting_marginals()
    rng = Random(cli.seed)
    print(json.dumps({
        "prior_normalizer": posterior.prior_normalizer(),
        "mass": str(posterior.normalizer),
        "evidence_mass": str(posterior.normalizer / posterior.prior_normalizer()),
        "sorting_marginals": None if marginal is None else [str(q) for q in marginal],
        "samples": [] if not posterior.normalizer else
            [posterior.sample(rng) for _ in range(cli.sample)],
    }, indent=2))


if __name__ == "__main__":
    main()
