#!/usr/bin/env python3
"""Exact scaled isometric reconciliation, including all root/scale solutions.

Only the Python standard library is required. All input edge lengths and all
output certificates use fractions. This is an arithmetic-operation algorithm;
it does not treat floating point tolerances as evidence of exact feasibility.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path


def frac(value):
    if isinstance(value, (float, bool)):
        raise ValueError('Use integer or string lengths, not JSON floating point numbers.')
    try:
        return F(value)
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        raise ValueError(f'Invalid exact rational: {value!r}') from exc


def number(x):
    return str(x.numerator) if x.denominator == 1 else str(x)


@dataclass
class Tree:
    """A finite positively weighted tree; labels identify its leaf vertices."""

    adj: dict
    labels: dict
    root: str | None

    @classmethod
    def read(cls, data):
        if not isinstance(data, dict):
            raise ValueError('Each tree must be a JSON object.')
        edges = data.get('edges', [])
        if not isinstance(edges, list):
            raise ValueError('edges must be a list of [vertex, vertex, length] triples.')
        labels = data.get('leaves', {})
        if not isinstance(labels, dict) or not labels:
            raise ValueError('A nonempty vertex-to-leaf-label dictionary is required.')
        if any(not isinstance(k, str) or not isinstance(v, str) or not v
               for k, v in labels.items()):
            raise ValueError('Vertex identifiers and nonempty labels must be strings.')
        if len(set(labels.values())) != len(labels):
            raise ValueError('Leaf identifiers in each tree must be unique; use leaf_map for copies.')
        adj = {v: {} for v in labels}
        for edge in edges:
            if not isinstance(edge, (list, tuple)) or len(edge) != 3:
                raise ValueError('Each edge must be [vertex, vertex, positive length].')
            u, v, raw = edge
            if not isinstance(u, str) or not isinstance(v, str) or u == v:
                raise ValueError('Edge endpoints must be distinct string identifiers.')
            w = frac(raw)
            if w <= 0:
                raise ValueError('Input edge lengths must be strictly positive.')
            adj.setdefault(u, {})
            adj.setdefault(v, {})
            if v in adj[u]:
                raise ValueError('Repeated edge.')
            adj[u][v] = adj[v][u] = w
        first = next(iter(adj))
        seen, stack = set(), [first]
        while stack:
            u = stack.pop()
            if u not in seen:
                seen.add(u)
                stack.extend(adj[u])
        if len(seen) != len(adj) or len(edges) != len(adj) - 1:
            raise ValueError('The input graph must be a connected tree.')
        root = data.get('root')
        if root is not None and root not in adj:
            raise ValueError('The prescribed root must name an existing vertex.')
        actual_leaves = {v for v in adj if len(adj[v]) <= 1}
        if set(labels) != actual_leaves:
            raise ValueError('The leaves dictionary must label exactly all degree-one vertices.')
        if len(adj) == 1:
            # A singleton input is regarded as already rooted in prepare().
            return cls(adj, labels, root)
        if root in actual_leaves:
            raise ValueError('A nontrivial tree cannot be rooted at a leaf.')
        for v in adj:
            if v not in actual_leaves and len(adj[v]) < (2 if v == root else 3):
                raise ValueError('Suppress degree-two vertices, except a prescribed root.')
        return cls(adj, labels, root)

    def distances(self):
        result = {}
        for source in self.adj:
            ds = {source: F(0)}
            stack = [(source, None)]
            while stack:
                u, parent = stack.pop()
                for v, length in self.adj[u].items():
                    if v != parent:
                        ds[v] = ds[u] + length
                        stack.append((v, u))
            result[source] = ds
        return result

    def charts(self):
        if self.root is not None:
            return [Chart(self.root, None, F(0))]
        if len(self.adj) == 1:
            raise ValueError('An unrooted one-vertex tree has no admissible internal root.')
        vertices = [Chart(v, None, F(0)) for v in sorted(self.adj)
                    if v not in self.labels]
        edges = [Chart(u, v, w) for u in sorted(self.adj)
                 for v, w in sorted(self.adj[u].items()) if u < v]
        return vertices + edges


@dataclass(frozen=True)
class Chart:
    """A fixed vertex, or the OPEN interior of one oriented edge."""

    u: str
    v: str | None
    length: F

    def profile(self, ds, leaf):
        base = ds[self.u][leaf]
        if self.v is None:
            return base, F(0)
        # Removing this edge puts the leaf on exactly one side.
        sign = -1 if base == self.length + ds[self.v][leaf] else 1
        return base, F(sign)

    def json(self):
        if self.v is None:
            return {'vertex': self.u}
        return {'edge': [self.u, self.v], 'length': number(self.length),
                'domain': 'open edge; coordinate measured from first endpoint'}


def reduce_rows(rows, dimension=3):
    """Streaming exact elimination: at most dimension independent rows survive."""
    pivots = {}
    for coefficients, rhs in rows:
        row = list(coefficients) + [rhs]
        for p in sorted(pivots):
            c = row[p]
            if c:
                row = [a - c * b for a, b in zip(row, pivots[p])]
        p = next((i for i in range(dimension) if row[i]), None)
        if p is None:
            if row[-1]:
                return None
            continue
        value = row[p]
        row = [x / value for x in row]
        # Existing later pivots cannot occur: the new row was reduced against
        # every pivot. Back elimination makes the displayed system canonical.
        for old in list(pivots):
            c = pivots[old][p]
            if c:
                pivots[old] = [a - c * b for a, b in zip(pivots[old], row)]
        pivots[p] = row
    return [(tuple(pivots[p][:-1]), pivots[p][-1]) for p in sorted(pivots)]


def simplify(inequalities):
    """Deduplicate a*x <= b (or < b), retaining the strongest parallel bound."""
    best = {}
    for coeff, rhs, strict in inequalities:
        coeff = tuple(coeff)
        first = next((abs(a) for a in coeff if a), None)
        if first is None:
            if rhs < 0 or (rhs == 0 and strict):
                return None
            continue
        coeff = tuple(a / first for a in coeff)
        rhs /= first
        old = best.get(coeff)
        if old is None or rhs < old[0] or (rhs == old[0] and strict):
            best[coeff] = (rhs, strict)
    return [(coeff, rhs, strict) for coeff, (rhs, strict) in sorted(best.items())]


def eliminate(inequalities, index):
    """Exact Fourier--Motzkin projection, preserving strict endpoint flags."""
    if inequalities is None:
        return None
    pos, neg, out = [], [], []
    for coeff, rhs, strict in inequalities:
        value = coeff[index]
        rest = coeff[:index] + coeff[index + 1:]
        if value > 0:
            pos.append((value, rest, rhs, strict))
        elif value < 0:
            neg.append((value, rest, rhs, strict))
        else:
            out.append((rest, rhs, strict))
    for p, pc, pb, ps in pos:
        for n, nc, nb, ns in neg:
            out.append((tuple((-n) * a + p * b for a, b in zip(pc, nc)),
                        (-n) * pb + p * nb, ps or ns))
    return simplify(out)


def one_interval(inequalities):
    """Project-free one-dimensional exact feasible interval."""
    if inequalities is None:
        return None
    lo = hi = None
    lo_open = hi_open = False
    for (a,), b, strict in inequalities:
        if not a:
            if b < 0 or (b == 0 and strict):
                return None
            continue
        value = b / a
        if a > 0:
            if hi is None or value < hi:
                hi, hi_open = value, strict
            elif value == hi:
                hi_open |= strict
        else:
            if lo is None or value > lo:
                lo, lo_open = value, strict
            elif value == lo:
                lo_open |= strict
    if lo is not None and hi is not None:
        if lo > hi or (lo == hi and (lo_open or hi_open)):
            return None
    return lo, lo_open, hi, hi_open


def interval_pick(interval):
    lo, _, hi, _ = interval
    if lo is not None and hi is not None:
        return (lo + hi) / 2
    if lo is not None:
        return lo + 1
    if hi is not None:
        return hi - 1
    return F(0)


def interval_json(interval):
    lo, lo_open, hi, hi_open = interval
    return {'lower': None if lo is None else number(lo), 'lower_open': lo_open,
            'upper': None if hi is None else number(hi), 'upper_open': hi_open}


def rational_witness(inequalities, dimension):
    if inequalities is None:
        return None
    if dimension == 0:
        return [] if simplify(inequalities) is not None else None
    projected = eliminate(inequalities, dimension - 1)
    rest = rational_witness(projected, dimension - 1)
    if rest is None:
        return None
    bounds = [((coeff[-1],), rhs - sum(a * x for a, x in zip(coeff[:-1], rest)), strict)
              for coeff, rhs, strict in inequalities]
    interval = one_interval(bounds)
    if interval is None:
        raise AssertionError('Projection produced a point with no lift.')
    return rest + [interval_pick(interval)]


def holds(inequalities, point):
    return all((sum(a * x for a, x in zip(coeff, point)) < rhs if strict
                else sum(a * x for a, x in zip(coeff, point)) <= rhs)
               for coeff, rhs, strict in inequalities)


def make_cell(gene, species, mapping, gd, sd, gc, sc, dilation, fixed_scale=None):
    gv = sorted(gene.labels)
    ref = gv[0]
    ag, sg = gc.profile(gd, ref)
    bs, ts = sc.profile(sd, mapping[ref])
    rows = []
    for leaf in gv[1:]:
        a, s = gc.profile(gd, leaf)
        b, t = sc.profile(sd, mapping[leaf])
        rows.append(((a - ag, s - sg, ts - t), b - bs))
    if gc.v is None:
        rows.append(((F(0), F(1), F(0)), F(0)))
    if sc.v is None:
        rows.append(((F(0), F(0), F(1)), F(0)))
    if fixed_scale is not None:
        rows.append(((F(1), F(0), F(0)), fixed_scale))
    rows = reduce_rows(rows)
    if rows is None:
        return None
    inequalities = [((F(-1), F(0), F(0)), F(0), True),
                    ((F(-1), F(0), F(0)), -dilation, False)]
    if gc.v is not None:
        inequalities.extend([((F(0), F(-1), F(0)), F(0), True),
                             ((-gc.length, F(1), F(0)), F(0), True)])
    if sc.v is not None:
        inequalities.extend([((F(0), F(0), F(-1)), F(0), True),
                             ((F(0), F(0), F(1)), sc.length, True)])
    for coeff, rhs in rows:
        inequalities.append((coeff, rhs, False))
        inequalities.append((tuple(-a for a in coeff), -rhs, False))
    inequalities = simplify(inequalities)
    scale_interval = one_interval(eliminate(eliminate(inequalities, 2), 1))
    if scale_interval is None:
        return None
    witness = rational_witness(inequalities, 3)
    assert witness is not None and holds(inequalities, witness)
    return {'gene_chart': gc, 'species_chart': sc, 'equalities': rows,
            'inequalities': inequalities, 'scale_interval': scale_interval,
            'witness': witness}


def orient(tree, chart, coordinate):
    """Create the literal rooted weighted graph for an admissible chart point."""
    adj = {u: dict(vs) for u, vs in tree.adj.items()}
    if chart.v is None:
        root = chart.u
        assert coordinate == 0
    else:
        assert 0 < coordinate < chart.length
        root = '__root__'
        while root in adj:
            root += '_'
        del adj[chart.u][chart.v]
        del adj[chart.v][chart.u]
        adj[root] = {chart.u: coordinate, chart.v: chart.length - coordinate}
        adj[chart.u][root] = coordinate
        adj[chart.v][root] = chart.length - coordinate
    parent, depth = {root: None}, {root: F(0)}
    stack = [root]
    while stack:
        u = stack.pop()
        for v, w in adj[u].items():
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + w
                stack.append(v)
    return root, adj, parent, depth


def ancestor_point(leaf, target_depth, root, parent, depth):
    if target_depth < 0:
        return {'stem_above': root, 'distance': number(-target_depth)}
    u = leaf
    while depth[u] > target_depth:
        p = parent[u]
        if p is None:
            raise AssertionError('Negative depth should have used the stem.')
        if depth[p] < target_depth:
            return {'edge': [p, u], 'distance_from_first': number(target_depth - depth[p])}
        u = p
    return {'vertex': u}


def construct_mapping(gene, species, mapping, cell):
    """Materialize the unique map at one rational feasible root/scale point."""
    alpha, z, y = cell['witness']
    gc, sc = cell['gene_chart'], cell['species_chart']
    gq, ga, gp, gh = orient(gene, gc, z / alpha)
    sr, sa, sp, sh = orient(species, sc, y)
    children = {u: [v for v in ga[u] if gp.get(v) == u] for u in ga}
    order = sorted(ga, key=lambda u: gh[u], reverse=True)
    representative = {}
    for u in order:
        representative[u] = u if u in gene.labels else representative[children[u][0]]
    leaf = next(iter(gene.labels))
    c = alpha * gh[leaf] - sh[mapping[leaf]]
    result = {}
    for u in ga:
        d = alpha * gh[u] - c
        result[u] = ancestor_point(mapping[representative[u]], d, sr, sp, sh)
    return {'alpha': number(alpha), 'gene_root_coordinate': number(z / alpha),
            'species_root_coordinate': number(y), 'leaf_height_offset': number(c),
            'added_stem_length': number(max(c, F(0))), 'gene_root_vertex': gq,
            'species_root_vertex': sr, 'node_map': result}


def prepare(data):
    if not isinstance(data, dict):
        raise ValueError('The input must be a JSON object.')
    gene, species = Tree.read(data['gene']), Tree.read(data['species'])
    if len(species.adj) == 1 and species.root is None:
        species.root = next(iter(species.adj))
    if len(gene.adj) == 1 and gene.root is None:
        # A singleton gene is already rooted; it is its single leaf.
        gene.root = next(iter(gene.adj))
    raw_mapping = data.get('leaf_map')
    if not isinstance(raw_mapping, dict) or set(raw_mapping) != set(gene.labels.values()):
        raise ValueError('leaf_map must specify every gene leaf label exactly once.')
    reverse_species = {label: v for v, label in species.labels.items()}
    if any(label not in reverse_species for label in raw_mapping.values()):
        raise ValueError('Every mapped species label must occur in the species tree.')
    mapping = {v: reverse_species[raw_mapping[label]] for v, label in gene.labels.items()}
    gd, sd = gene.distances(), species.distances()
    leaves = sorted(gene.labels)
    ratios = [sd[mapping[a]][mapping[b]] / gd[a][b]
              for i, a in enumerate(leaves) for b in leaves[i + 1:]]
    dilation = max(ratios, default=F(0))
    return gene, species, mapping, gd, sd, dilation


def solve(data):
    gene, species, mapping, gd, sd, dilation = prepare(data)
    fixed_scale = frac(data['scale']) if 'scale' in data else None
    if fixed_scale is not None and fixed_scale <= 0:
        raise ValueError('The fixed scale must be positive.')
    gcharts, scharts = gene.charts(), species.charts()
    cells = []
    for gc in gcharts:
        for sc in scharts:
            cell = make_cell(gene, species, mapping, gd, sd, gc, sc, dilation, fixed_scale)
            if cell is not None:
                cells.append(cell)
    return gene, species, mapping, dilation, cells, len(gcharts) * len(scharts)


def serialize_cell(gene, species, mapping, cell, full_map=False):
    alpha, z, y = cell['witness']
    witness = {'alpha': number(alpha), 'gene_root_coordinate': number(z / alpha),
               'species_root_coordinate': number(y)}
    if full_map:
        witness = construct_mapping(gene, species, mapping, cell)
    return {'gene_root': cell['gene_chart'].json(), 'species_root': cell['species_chart'].json(),
            'variables': ['alpha', 'z = alpha * gene_root_coordinate', 'species_root_coordinate'],
            'equalities': [{'coefficients': list(map(number, row)), 'rhs': number(rhs)}
                           for row, rhs in cell['equalities']],
            'halfspaces': [{'coefficients': list(map(number, row)), 'rhs': number(rhs),
                            'strict': strict} for row, rhs, strict in cell['inequalities']],
            'scale_projection': interval_json(cell['scale_interval']),
            'witness': witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON trees, leaf_map and optional fixed scale')
    parser.add_argument('--output', type=Path, help='Write certificate JSON here (otherwise stdout)')
    parser.add_argument('--all-maps', action='store_true',
                        help='Also materialize a full node map for every cell; may take O(N^4) time.')
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        gene, species, mapping, dilation, cells, count = solve(data)
        result = {'status': 'feasible' if cells else 'infeasible',
                  'arithmetic': 'exact rational', 'dilation_lower_bound': number(dilation),
                  'root_chart_pairs_examined': count, 'nonempty_cells': len(cells),
                  'cells': [serialize_cell(gene, species, mapping, c, args.all_maps) for c in cells],
                  'first_reconciliation': construct_mapping(gene, species, mapping, cells[0])
                    if cells else None}
    except (ValueError, KeyError, TypeError, json.JSONDecodeError) as exc:
        parser.error(str(exc))
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
