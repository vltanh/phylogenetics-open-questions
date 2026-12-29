"""Exact witnesses, population recovery and repeatable alignment experiments."""
import argparse
from fractions import Fraction as F
import itertools
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

from infer import calibrate, category_means, fit_family, infer_nine, neighbor_joining, quartet_roots, similarities


# Root 7 is an arbitrary internal vertex. Lengths are in slow-mode units.
EDGES = [(7,0,0.08), (7,1,0.81), (7,8,0.23), (8,2,0.31), (8,9,0.17),
         (9,3,0.61), (9,10,0.21), (10,4,0.14), (10,11,0.19), (11,5,0.46), (11,6,0.09)]
N = 7
PI = np.array([0.32, 0.17, 0.28, 0.23])
SHAPE = 0.8


def path_distances():
    d = np.full((12, 12), np.inf)
    np.fill_diagonal(d, 0)
    for a, b, length in EDGES:
        d[a,b] = d[b,a] = length
    for k in range(len(d)):
        d = np.minimum(d, d[:, k, None] + d[None, k, :])
    return d[:N, :N]


def collision():
    old = [F(m, 5) for m in (37, 33, 28, 28, 23, 17)]
    new = [F(m, 100) for m in (2109, 1749, 1344, 1344, 989, 629)]
    assert all((1+a/2)**2 == 1+b for a,b in zip(old,new))
    assert old[0]+old[5] < old[1]+old[4] == old[2]+old[3]
    assert new[2]+new[3] < new[1]+new[4] == new[0]+new[5]
    d = np.zeros((5, 5))
    for (i,j), x in zip(itertools.combinations(range(4), 2), old):
        d[i,j] = d[j,i] = float(x)
    d[:4,4] = d[4,:4] = np.array([4.2+.07, 3.2+.07, 2.2+.13, 1.2+.13])+.8
    sim = (1+d/2)**(-2)
    roots = quartet_roots(-np.log(sim), (0,1,2,3), (.05,50))
    assert all(min(abs(x-y) for x in roots) < 1e-9 for y in (1,2))
    sparse = {f"{i+1}{j+1}": float(sim[i,j]) for i,j in itertools.combinations(range(5),2) if (i,j) != (3,4)}
    ranked = infer_nine(sparse)
    assert len(ranked) >= 2 and abs(ranked[0]["gamma_shape"]-2) < 1e-9
    assert ranked[1]["quartet_loss"] > 1e-8
    shape, recovered, loss, _ = calibrate(sim)
    assert abs(shape-2) < 1e-9 and np.max(abs(recovered-d)) < 1e-9 and loss < 1e-20


def sharp_placements():
    pairs = list(itertools.combinations(range(1,6), 2))
    original = dict(zip(itertools.combinations(range(1,5), 2),
                        [F(i,5) for i in (37,33,28,28,23,17)]))
    totals = [(F(3858,100),F(3858,100),F(3744,100)),
              (F(5853,100),F(6005,100),F(6005,100))]
    for t, expected in zip((F(4), F(39,5)), totals):
        d = original.copy()
        for leaf, u in enumerate((F(4),F(17,5),F(13,5),F(8,5)),1):
            d[leaf,5] = t+u
        h = {ij: x+x*x/4 for ij,x in d.items()}
        assert (h[1,2]+h[3,5], h[1,3]+h[2,5],h[1,5]+h[2,3]) == expected
        for i,j in itertools.combinations((1,2,3),2):
            assert abs(h[i,5]-h[j,5]) < h[i,j] < h[i,5]+h[j,5]
        if t == 4:
            lengths = [F(12),F(852,100),F(492,100),F(112,100),F(12),F(32,100),F(1,4)]
            splits = [{i} for i in range(1,6)] + [{1,5},{2,3}]
            for ij in pairs:
                assert sum(x for x,side in zip(lengths,splits) if len(set(ij)&side)==1) == h[ij]

def family_recovery():
    d = path_distances()
    for count, invariant in ((0,.12),(4,0.),(4,.12)):
        if count:
            rates = category_means(SHAPE,count)
            assert np.isclose(np.mean(rates), 1)
            variable = np.exp(-d[...,None]*rates/(1-invariant)).mean(axis=-1)
        else:
            variable = (1+d/(SHAPE*(1-invariant)))**(-SHAPE)
        sim = invariant+(1-invariant)*variable
        shape, mass, _, recovered, loss = fit_family(
            sim,(.3,3.),7,count,.25 if invariant else 0.,5)
        assert abs(shape-SHAPE) < 1e-5 and abs(mass-invariant) < 1e-5
        assert np.max(np.abs(recovered-d)) < 1e-5 and loss < 1e-15


def population():
    d = path_distances()
    for alpha in (.15, .8, 3.5, 15.):
        sim = np.exp(-alpha*np.log1p(d/alpha))
        shape, recovered, _, _ = calibrate(sim)
        assert abs(shape-alpha) < 1e-8 and np.max(abs(d-recovered)) < 1e-8
    # A genuinely multirate reversible generator and a finite positive quadrature-free
    # calculation of its gamma mixture by symmetric spectral calculus.
    exchange = np.array([[0,1,.7,2],[1,0,1.3,.3],[.7,1.3,0,.5],[2,.3,.5,0]])
    q = exchange * PI
    np.fill_diagonal(q, -q.sum(axis=1))
    root_pi = np.sqrt(PI)
    rates, u = np.linalg.eigh(-q * root_pi[:,None] / root_pi[None,:])
    assert abs(rates[0]) < 1e-12 and rates[1] > 0 and rates[-1] > rates[1]
    sim = np.eye(N)
    for i,j in itertools.combinations(range(N),2):
        whitened = (u*(1+d[i,j]*rates/SHAPE)**(-SHAPE)) @ u.T
        sim[i,j] = sim[j,i] = np.linalg.eigvalsh(whitened)[-2]
    shape, recovered, _, _ = calibrate(sim)
    assert abs(shape-SHAPE) < 1e-8 and np.max(abs(recovered-rates[1]*d)) < 1e-8


def simulate(sites, seed, edges=EDGES):
    rng = np.random.default_rng(seed)
    rates = rng.gamma(SHAPE, 1/SHAPE, sites)
    seqs = {7: rng.choice(4, sites, p=PI)}
    for parent, child, length in edges:
        inherited = rng.random(sites) < np.exp(-rates*length)
        seqs[child] = np.where(inherited, seqs[parent], rng.choice(4, sites, p=PI))
    return np.stack([seqs[i] for i in range(N)])


def check_cli():
    data = simulate(30000, 147)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/"alignment.fa"
        chars = np.array(list("ACGT"))
        path.write_text("".join(f">leaf{i}\n{''.join(chars[row])}\n" for i,row in enumerate(data)))
        for model in ("f81","gtr"):
            cmd = [sys.executable, str(Path(__file__).with_name("infer.py")), str(path), "--model", model]
            report = json.loads(subprocess.check_output(cmd))
            q = np.array(report["generator"])
            assert np.allclose(q.sum(axis=1), 0)
            assert np.isclose(-np.dot(report["stationary"], q.diagonal()), 1)
            assert report["complete_columns"] == 30000 and report["tree"].endswith(";")
            assert all(f"'leaf{i}'" in report["tree"] for i in range(N))


def splits_from_newick(tree):
    # Test labels are simple integers. Parse the implementation's own Newick output.
    import re
    tokens = iter(re.findall(r"'[0-9]+'|[(),;]", tree))
    splits = set()
    def read(token):
        if token.startswith("'"):
            return {int(token.strip("'"))}
        group = read(next(tokens))
        sep = next(tokens)
        while sep == ",":
            group |= read(next(tokens))
            sep = next(tokens)
        assert sep == ")"
        rest = set(range(N))-group
        if min(len(group),len(rest)) >= 2:
            splits.add(tuple(sorted(min((group,rest), key=lambda x:(len(x),sorted(x))))))
        return group
    assert read(next(tokens)) == set(range(N))
    return splits


def experiment(reps):
    truth = {(0,1),(0,1,2),(4,5,6),(5,6)}
    assert splits_from_newick(neighbor_joining(path_distances(),list(map(str,range(N))))[0]) == truth
    for sites in (2000, 20000, 100000):
        shapes, exact = [], 0
        for seed in range(reps):
            data = simulate(sites, 41000+seed)
            sim, _, _ = similarities(data, 4, "f81")
            try:
                shape, dist, _, _ = calibrate(sim)
            except ValueError:
                continue
            shapes.append(shape)
            tree, _ = neighbor_joining(dist, list(map(str, range(N))))
            exact += int(splits_from_newick(tree)==truth)
        print(sites, len(shapes), exact, np.round(np.quantile(shapes,[.25,.5,.75]),3)
              if shapes else "no estimates")


def stress_experiment(reps):
    # A contrasting design selected for failure of the homogeneous correction
    # on exact population distances. Topology and shape are unchanged.
    pendants = [.06, 1.60, .20, 1.80, .068, 1.90, .08]
    edges = [(a,b,pendants[b] if b < N else .08*(1+.1*(b-9))) for a,b,_ in EDGES]
    truth = {(0,1),(0,1,2),(4,5,6),(5,6)}
    def correct_tree(dist):
        tree,_ = neighbor_joining(dist, list(map(str,range(N))))
        return int(splits_from_newick(tree) == truth)
    for sites in (2000, 20000, 100000):
        homogeneous, fitted, oracle, failures = 0, 0, 0, 0
        shapes = []
        for seed in range(reps):
            data = simulate(sites,53000+seed,edges)
            sim,_,_ = similarities(data,4,"f81")
            logs = -np.log(sim)
            homogeneous += correct_tree(logs)
            oracle += correct_tree(SHAPE*np.expm1(logs/SHAPE))
            try:
                shape,dist,_,_ = calibrate(sim)
            except ValueError:
                failures += 1
                continue
            fitted += correct_tree(dist)
            shapes.append(shape)
        print("stress",sites,homogeneous,fitted,oracle,failures,
              round(float(np.median(shapes)),3) if shapes else "no estimates")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--replicates", type=int, default=0)
    args = parser.parse_args()
    collision()
    sharp_placements()
    family_recovery()
    population()
    check_cli()
    if args.replicates:
        experiment(args.replicates)
        stress_experiment(args.replicates)
    print("Verification passed.")
