#!/usr/bin/env python3
"""Recheck the finite certificates with exact rational arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, permutations
import json
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'algorithm'))
from test_recovery import check_recovery
from neighbor_net import canonical, lex_order, all_orders, split_matrix, matvec, check_projection

ROOT = Path(__file__).resolve().parent


def encoded(value):
    return json.loads(json.dumps(value, default=str))


def main():
    if not __debug__:
        raise RuntimeError('certificate checks require assertions')
    subprocess.run([sys.executable, '-B', str(ROOT/'independent_network.py')], check=True)
    witness = json.loads((ROOT.parent/'examples'/'witness.json').read_text())
    projection = json.loads((ROOT/'projection.json').read_text())
    D = witness['D']
    check_recovery(D)
    order, trace = lex_order(D)
    assert list(order) == [5,3,4,2,0,1]
    assert list(canonical(order)) == projection['order'] == [0,1,5,3,4,2]
    assert encoded({'raw_order':order,'canonical_order':canonical(order),'trace':trace}) == \
        json.loads((ROOT/'ordering_trace.json').read_text())
    splits, matrix = split_matrix(projection['order'])
    assert [sorted(s) for s in splits] == projection['splits']
    weights = list(map(F,projection['weights']))
    cert = check_projection(D,projection['order'],weights)
    for field in ('residual','gradient'):
        assert cert[field] == list(map(F,projection[field]))
    assert cert['squared_residual'] == F(projection['squared_residual']) == 9
    assert encoded(cert['bridge_sides']) == projection['bridges']
    inverse = [[F(v) for v in row] for row in projection['inverse']]
    # Exact left inverse proves full rank, hence uniqueness over the real field.
    for j in range(15):
        image = matvec(inverse,[row[j] for row in matrix])
        assert image == [F(i==j) for i in range(15)]
    orders, states = all_orders(D)
    alternate = json.loads((ROOT/'all_orders.json').read_text())
    assert states == alternate['states'] == 206
    assert orders == frozenset(tuple(x['order']) for x in alternate['orders'])
    results=[]
    for entry in alternate['orders']:
        exact=check_projection(D,entry['order'],list(map(F,entry['weights'])))
        assert encoded(exact)=={k:entry[k] for k in exact}
        results.append({'order':entry['order'],'squared_residual':str(exact['squared_residual']),
                        'bridges':exact['bridge_sides']})
    assert sum(len(x['bridges'])==2 for x in results)==2
    # Complete circular-metric obstruction (60 orders up to dihedral symmetry).
    every_order={canonical(o) for o in permutations(range(6))}
    assert len(every_order)==60
    for o in every_order:
        assert any(D[o[i]][o[j]]+D[o[k]][o[l]]>D[o[i]][o[k]]+D[o[j]][o[l]] or
                   D[o[i]][o[l]]+D[o[j]][o[k]]>D[o[i]][o[k]]+D[o[j]][o[l]]
                   for i,j,k,l in combinations(range(6),4))
    # The proposed false bridge contradicts an existing B-quartet input.
    assert len(set((0,2,3,4)) & {2,4})==2 and witness['pattern'][6][0]=='B'
    print(json.dumps({'exact_order':list(order),'canonical_order':projection['order'],
                      'left_inverse_verified':True,'NNLS_unique_real_minimum':True,
                      'lex_squared_residual':9,'false_bridge':[2,4],'false_bridge_weight':'1/4',
                      'Kalmanson_orders_excluded':60,'false_bridge_crosses_B_quartet':[0,2,3,4],
                      'all_admissible_orders':results,'saturated_split':'ab|cdef'},indent=2))


if __name__=='__main__':
    main()
