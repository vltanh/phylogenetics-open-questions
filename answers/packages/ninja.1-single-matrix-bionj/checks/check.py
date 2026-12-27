"""Exact two-matrix references and an optional patched-native comparison."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run
import re
import sys

from ninja_bionj import bionj


WITNESS = [
    [0, 36, 24, 21, 31, 27],
    [36, 0, 34, 29, 22, 40],
    [24, 34, 0, 40, 37, 33],
    [21, 29, 40, 0, 35, 38],
    [31, 22, 37, 35, 0, 32],
    [27, 40, 33, 38, 32, 0],
]


def binary_trees(n):
    if n == 3:
        yield [(0, -1), (1, -1), (2, -1)]
        return
    for edges in binary_trees(n-1):
        for index, (a, b) in enumerate(edges):
            vertex = 2-n
            yield edges[:index]+edges[index+1:]+[(a,vertex),(b,vertex),(n-1,vertex)]


def metric(n, edges):
    tree = {}
    for a, b, w in edges:
        tree.setdefault(a, []).append((b,w))
        tree.setdefault(b, []).append((a,w))
    distances = [[0]*n for _ in range(n)]
    for a in range(n):
        queue = [(a, a, 0)]
        for u, parent, length in queue:
            if 0 <= u < n:
                distances[a][u] = length
            queue.extend((v,u,length+w) for v,w in tree[u] if v != parent)
    return distances


def align(m):
    matrix, full, calls = bionj(m, filtered=False, offset=False)
    actual, portable, used = bionj(m)
    assert actual == matrix and portable == full and used <= calls
    return full


def recovery():
    rng = Random(452021)
    checked = clipped = 0
    for n in range(4,8):
        for tree in binary_trees(n):
            model = metric(n, [(a,b,Fraction(rng.randint(1,8),50) if max(a,b) >= 0
                                else Fraction(rng.randint(10,22),10)) for a,b in tree])
            for a,b in combinations(range(n),2):
                floor = max(-49, 1-int(100*model[a][b]))
                error = Fraction(rng.randint(floor,49),100)
                model[a][b] = model[b][a] = model[a][b]+error
            trace = align(model)
            clipped += sum(w in (0,1) for _,_,_,w in trace)
            checked += 1
    for _ in range(240):
        n = rng.randint(5,10)
        model = [[0]*n for _ in range(n)]
        for a,b in combinations(range(n),2):
            model[a][b] = model[b][a] = rng.randint(20,40)
        trace = align(model)
        clipped += sum(w in (0,1) for _,_,_,w in trace)
        checked += 1
    assert clipped > 300
    assert align([[0]*7 for _ in range(7)])[0][3] == Fraction(1,2)
    print(f"{checked:,} exact traces agree with full BioNJ, including {clipped} clipped weights")


def old_bound():
    trace = align(WITNESS)
    assert trace[:2] == [(1,4,-230,Fraction(21,44)),(0,3,Fraction(-6669,44),Fraction(355,504))]
    d = WITNESS
    m = len(d)
    n = m-1
    s = list(map(sum,d))
    a,b,q,weight = trace[0]
    limb_a = Fraction(d[a][b],2)+Fraction(s[a]-s[b],2*(m-2))
    limb_b = d[a][b]-limb_a
    keep = set(range(m))-{a,b}
    new = {k:weight*(d[a][k]-limb_a)+(1-weight)*(d[b][k]-limb_b) for k in keep}
    next_s = {k:s[k]-d[a][k]-d[b][k]+new[k] for k in keep}
    delta = {k:(n-2)*s[k]-(m-2)*next_s[k] for k in keep}
    maximum = max(delta[i]+delta[j] for i,j in combinations(sorted(keep),2))
    frozen_q = (m-2)*d[0][3]-s[0]-s[3]
    wrong_bound = Fraction((n-2)*frozen_q+maximum,m-2)
    incumbent = min((n-2)*new[k]-next_s[k]-sum(new.values()) for k in keep)
    assert (wrong_bound, incumbent, trace[1][2]) == (-149,Fraction(-3293,22),Fraction(-6669,44))
    assert wrong_bound > incumbent > trace[1][2]
    print("Published maximum-delta bound skips the true second minimizer on a six-taxon metric")


def workload():
    n = 128
    active = list(range(n))
    edges = []
    internal = -1
    while len(active) > 2:
        layer = []
        for a, b in zip(active[::2], active[1::2]):
            edges.extend([(a,internal,1),(b,internal,1)])
            layer.append(internal)
            internal -= 1
        active = layer
    edges.append((*active, 2))
    d = metric(n, edges)
    _, full, complete_calls = bionj(d, filtered=False, offset=False)
    _, fast, filter_calls = bionj(d)
    assert complete_calls > filter_calls and full == fast
    print(f"{n} taxa: {filter_calls:,} filter Q evaluations versus {complete_calls:,} all-pairs")


def native(binary, folder):
    binary = Path(binary).resolve()
    folder = Path(folder).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    ncases = 0
    rng = Random(455)
    matrices = [WITNESS]
    for n in range(5,13):
        for edges in list(binary_trees(min(n,7)))[:3]:
            # The generator lists only small trees. Distinct rational edge
            # lengths reduce score ties among inequivalent cherries.
            size = max(a for pair in edges for a in pair)+1
            matrices.append(metric(size, [(a,b,Fraction(rng.randint(3,250),13)) for a,b in edges]))
    for case, matrix in enumerate(matrices):
        n = len(matrix)
        inp = folder/"test.phy"
        inp.write_text(str(n)+"\n"+"".join("t"+str(i)+" "+" ".join(f"{float(x):.10f}" for x in row)+"\n"
                                         for i,row in enumerate(matrix)))
        result = run([binary,"--bionj","--in_type","d","--memory","0.11","--tmp_dir",
                      folder,"--verbose","3",inp], capture_output=True, text=True,
                     check=True, timeout=25)
        observed = [tuple(sorted(map(int,p))) for p in re.findall(r"join \d+: (\d+) \(\d+\) \+ (\d+) \(\d+\)",result.stderr)]
        expected = [(u,v) for u,v,_,_ in bionj(matrix,filtered=False,offset=False)[1]]
        # At four taxa, complementary pairs have equal Q. Either pair gives
        # the same unrooted resolution. All earlier chosen cherries must agree.
        assert observed[:n-4] == expected[:n-4], (case, observed, expected)
        if observed[n-4] != expected[n-4]:
            survivors = set(range(n))
            for i, pair in enumerate(observed[:n-4]):
                survivors.difference_update(pair)
                survivors.add(n+i)
            assert set(observed[n-4]) == survivors-set(expected[n-4]), (case,observed,expected)
        assert result.stdout.count(":") >= n
        ncases += 1
    print(f"{ncases} native external-memory engine comparisons against full BioNJ")

    n = 350
    inp = folder/"forced-heap.phy"
    inp.write_text(str(n)+"\n"+"".join(f"t{i} "+" ".join("0" if i==j else "1" for j in range(n))
                    +"\n" for i in range(n)))
    output = run([binary,"--bionj","--in_type","d","--memory","0.11","--tmp_dir",
                  folder,"--verbose","3",inp], capture_output=True, text=True,
                 check=True, timeout=35)
    assert "froze candidate list" in output.stderr
    observed = [tuple(sorted(map(int,p))) for p in re.findall(r"join \d+: (\d+) \(\d+\) \+ (\d+) \(\d+\)",output.stderr)]
    active = set(range(n))
    for i, pair in enumerate(observed):
        expected = tuple(sorted(active)[:2])
        assert pair == expected
        active.difference_update(pair)
        active.add(n+i)
    assert len(active) == 1
    print(f"{n}-taxon tied fixture exercised frozen native heaps with lexicographic joins")


def native_disk(binary, folder):
    binary = Path(binary).resolve()
    folder = Path(folder).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    n = 3072
    inp = folder/"balanced.phy"
    with inp.open("w") as stream:
        print(n, file=stream)
        for i in range(n):
            print(f"t{i}", " ".join(str(2*(i^j).bit_length()) for j in range(n)), file=stream)
    result = run([binary,"--bionj","--in_type","d","--memory","0.10","--tmp_dir",
                  folder,"--verbose","2",inp], capture_output=True, text=True,
                 check=True, timeout=90)
    assert "matrix partly on disk" in result.stderr
    assert re.search(r"window flushes [1-9][0-9.]*", result.stderr)
    whole = (1 << n) - 1

    def canonical(v):
        return min(v, whole ^ v)

    expected = set()
    span = 2
    while span < 2*n:
        for a in range(0,n,span):
            b = min(n,a+span)
            if 1 < b-a < n-1:
                expected.add(canonical(((1 << b-a)-1) << a))
        span *= 2
    tokens = iter(re.findall(r"t[0-9]+|[(),;]",result.stdout))
    observed = set()

    def parse(first):
        if first != "(":
            return 1 << int(first[1:])
        group = 0
        while True:
            group |= parse(next(tokens))
            if next(tokens) == ")":
                if 1 < group.bit_count() < n-1:
                    observed.add(canonical(group))
                return group

    assert parse(next(tokens)) == whole
    assert observed == expected, (len(observed), len(expected))
    print(f"{n:,} taxa recovered every split with actual native distance-window flushes")


if __name__ == "__main__":
    recovery()
    old_bound()
    workload()
    if len(sys.argv) > 1:
        native(sys.argv[1],sys.argv[2])
        if len(sys.argv) > 3 and sys.argv[3] == '--large':
            native_disk(sys.argv[1],sys.argv[2])
