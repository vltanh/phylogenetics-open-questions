"""Independent transform, heterogeneous edge, and end-to-end alignment checks."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, gamma, pi, sqrt
from pathlib import Path
import argparse
import json
import subprocess
import sys
import tempfile

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm, null_space

import rate_models
from infer import commuting_channel, commuting_edges, k3p_edge_rates, neighbor_joining, quartet_loss
from verify import EDGES, N, path_distances, splits_from_newick

FULL = np.array(list(combinations(range(N),4)))
NAMES = list(map(str,range(N)))
CHAR = np.array([[0,2,2], [2,0,2], [2,2,0]])


def invariant_placements():
    a,b,c,d,h,g = F(1,12),F(5,12),F(3,4),F(5,6),F(5,6),F(1,6)
    q = F(1,48)
    rows = [[a*b,a*c*h,a*d*h,b*c*h,b*d*h,c*d]]
    for w in (F(1,6),F(10,77)):
        rows.append([a*b,a*c*h,g*w,b*c*h,a*b*w/g,a*c*h*w/g])
    for s,den,expected in zip(rows,[10368,13824,1064448],[(87,87,92),(6,6,23),(292,207,207)]):
        assert min(s)>q
        products = tuple(den*(v-q)*(w-q) for v,w in zip(s[:3],reversed(s[3:])))
        assert products == expected
        ys = dict(zip(combinations(range(4),2),[(v-q)/(1-q) for v in s]))
        for i,j,k in combinations(range(4),3):
            x,y,z=ys[i,j],ys[i,k],ys[j,k]
            assert min(x-y*z,y-x*z,z-x*y)>0


def population_similarity(x, family, parameter):
    if family == "inverse-gaussian":
        return exp(-2*x/(1+sqrt(1+2*parameter*x)))
    if family == "invariant":
        return parameter + (1-parameter)*exp(-x/(1-parameter))
    if family == "lognormal":
        integrand = lambda z: exp(-z*z/2-x*exp(parameter*z-parameter**2/2))/sqrt(2*pi)
        return quad(integrand, -13., 13., epsabs=1e-13)[0]
    scale = gamma(1+1/parameter)
    return quad(lambda u: exp(-u-x*u**(1/parameter)/scale), 0., np.inf,
                epsabs=1e-13, epsrel=1e-13)[0]


def run_cli(path, *args):
    cmd = [sys.executable, str(Path(__file__).with_name("infer.py")), str(path), *map(str,args)]
    return json.loads(subprocess.check_output(cmd))


def rate_checks(tmp):
    d = path_distances()
    for family, parameter, interval in (("inverse-gaussian",1.3,(.2,2.)),
                                        ("invariant",.21,(.02,.35)),
                                        ("weibull",.86,(.5,1.5)),
                                        ("lognormal",.73,(.2,1.5))):
        sim = np.vectorize(lambda x: population_similarity(x, family, parameter))(d)
        np.fill_diagonal(sim,1.)
        readings = {f"{i+1}{j+1}": sim[i,j] for i,j in combinations(range(5),2) if (i,j)!=(3,4)}
        path = tmp/"pairs.json"
        path.write_text(json.dumps(readings))
        report = run_cli(path,"--nine-pairs","--rates",family,"--shape-bounds",*interval)
        best = report["ranked_candidates"][0]
        estimate = best[rate_models.PARAMETER[family]]
        assert abs(estimate-parameter) < 1e-6 and best["quartet_loss"] < 1e-16, (family, best)
        recovered = rate_models.inverse(sim, family, estimate)
        assert np.max(abs(recovered-d)) < 1e-6
        print(f"{family} nine pairs: {estimate:.9g} (true {parameter:g})")


def path_edges(i, dest, parent=-1):
    if i == dest:
        return []
    for k,(u,v,_) in enumerate(EDGES):
        if i not in (u,v):
            continue
        w = v if i == u else u
        if w == parent:
            continue
        path = path_edges(w,dest,i)
        if path is not None:
            return [k, *path]
    return None


def shared_slow():
    f,g,h = np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
    basis = np.array([f,g,h]).T
    p = .21
    times = np.array([e[2] for e in EDGES])
    edge_matrices = []
    lambdas = []
    for i,length in enumerate(times):
        slow = .8+.1*(i%5)
        w = np.cos(.37*i)*g + np.sin(.37*i)*h
        H = slow*basis@basis.T + .23*np.outer(w,w) + .04*np.outer(h,h)
        assert max((H-np.diag(np.diag(H))).ravel()) <= 0 and np.allclose(H.sum(axis=1),0)
        lambdas.append(slow)
        edge_matrices.append(expm(-length*H/(1-p)))
    sim = np.eye(N)
    d = np.zeros_like(sim)
    asymmetry = []
    for i,j in combinations(range(N),2):
        path = path_edges(i,j)
        J = np.eye(4)
        for edge in path:
            J = J @ edge_matrices[edge]
        J = p*np.eye(4)+(1-p)*J
        restricted = basis.T @ J @ basis
        asymmetry.append(np.linalg.norm(J-J.T))
        sim[i,j] = sim[j,i] = np.linalg.eigvalsh((restricted+restricted.T)/2)[-1]
        d[i,j] = d[j,i] = times[path] @ np.array(lambdas)[path]
    assert max(asymmetry) > 1e-5
    assert np.allclose(sim, p+(1-p)*np.exp(-d/(1-p)))
    best = rate_models.fit(sim,FULL,"invariant",(.03,.4),7,quartet_loss)[0]
    assert abs(best["parameter"]-p) < 1e-9
    print(f"noncommuting path tables: max asymmetry {max(asymmetry):.4g}, fitted p={best['parameter']:.8f}")


def commuting_population():
    pi = np.array([.18,.23,.28,.31])
    root_pi = np.sqrt(pi)
    basis = null_space(root_pi[None,:])
    rng = np.random.default_rng(418)
    rotation = np.linalg.qr(rng.normal(size=(3,3)))[0]
    modes = basis @ rotation
    rates = np.array([ell * np.roll([.83,1.,1.24], k%3) for k,(_,_,ell) in enumerate(EDGES)])
    H = (modes * rates[:,None,:]) @ modes.T
    integrated = -H * root_pi[None,None,:] / root_pi[None,:,None]
    assert np.min(integrated[:,~np.eye(4,dtype=bool)]) > 0
    pairs = np.array(list(combinations(range(N),2)))
    p = .17
    path = np.array([rates[path_edges(i,j)].sum(axis=0) for i,j in pairs])
    reduced = (rotation * (p+(1-p)*np.exp(-path/(1-p)))[:,None,:]) @ rotation.T
    sim, clipped = commuting_channel(reduced,pairs,N,1e-12)
    assert clipped == 0
    best = rate_models.fit(sim,FULL,"invariant",(.02,.25),7,quartet_loss)[0]
    assert abs(best["parameter"]-p)<1e-8
    invert = lambda s: rate_models.inverse(s,"invariant",best["parameter"])
    _,_,edges,clips = commuting_edges(reduced,pairs,pi,basis,NAMES,invert,p,1e-12)
    assert clips == 0
    for k in range(len(EDGES)):
        side = {str(i) for i in range(N) if k in path_edges(7,i)}
        e = next(e for e in edges if set(e["split_side"]) in (side,set(NAMES)-side))
        assert np.allclose(e["integrated_generator"],integrated[k],atol=1e-10,rtol=0)
    print("commuting unknown eigenbasis: recovered all eleven integrated 4x4 generators")


def directed_contrast():
    # Positive nonsymmetric generators with symmetric projected jumps. Root law
    # is different in the invariant and active rate classes.
    signs = np.array([1.,1.,-1.,-1.])
    p = .18
    qs = []
    parents = {v:(u,k) for k,(u,v,_) in enumerate(EDGES)}
    root = 7
    kernels = []
    sizes = {root: np.array([.55,.24,.08,.13])}
    for k,(u,v,length) in enumerate(EDGES):
        q = .25+.07*(k%4)
        Q = np.array([[0, .4+.03*k, .9*q, .1*q],
                      [.11, 0, .25*q, .75*q],
                      [.28*q, .72*q, 0, .8],
                      [.65*q, .35*q, .24+.02*k, 0]])
        np.fill_diagonal(Q,-Q.sum(axis=1))
        assert np.allclose(Q@signs,-2*q*signs)
        assert not np.isclose(Q[0,1]*Q[1,2]*Q[2,0],Q[0,2]*Q[2,1]*Q[1,0])
        K = expm(length*Q/(1-p))
        sizes[v] = sizes[u] @ K
        qs.append(2*q*length)
        kernels.append(K)
    def lineage(i):
        chain = [i]
        while chain[-1] != root:
            chain.append(parents[chain[-1]][0])
        return chain
    def down(tip,mrca):
        product = np.eye(4)
        while tip != mrca:
            prev,k = parents[tip]
            product = kernels[k] @ product
            tip = prev
        return product
    sim = np.eye(N)
    for i,j in combinations(range(N),2):
        mrca = next(a for a in lineage(i) if a in lineage(j))
        pair = down(i,mrca).T @ np.diag(sizes[mrca]) @ down(j,mrca)
        pair = (1-p)*pair + p*np.diag([.01,.07,.63,.29])
        sim[i,j] = sim[j,i] = signs @ pair @ signs
        dim = sum(qs[k] for k in path_edges(i,j))
        assert np.isclose(sim[i,j], p+(1-p)*exp(-dim/(1-p)))
    best = rate_models.fit(sim,FULL,"invariant",(.04,.3),7,quartet_loss)[0]
    assert abs(best["parameter"]-p) < 1e-9
    print(f"directed nonstationary four-state model: fitted p={best['parameter']:.8f}")


def kimura(tmp, replicates):
    intensity = np.array([np.roll(np.array([.45,.14,.23]), k%3)*ell
                          for k,(_,_,ell) in enumerate(EDGES)])
    rates = intensity @ CHAR.T
    assert len(set(np.argmin(rates, axis=1))) == 3
    distances = np.zeros((3,N,N))
    for i,j in combinations(range(N),2):
        distances[:,i,j] = distances[:,j,i] = rates[path_edges(i,j)].sum(axis=0)
    tree,_,top = neighbor_joining(distances[0],NAMES,return_topology=True)
    results = k3p_edge_rates(distances,NAMES,top)
    def key(side):
        side = set(side)
        return tuple(sorted(min((side, set(NAMES)-side), key=lambda z:(len(z), sorted(z)))))
    truth = {}
    for e in range(len(EDGES)):
        side = [str(i) for i in range(N) if e in path_edges(7,i)]
        truth[key(side)] = intensity[e]
    assert len(results) == len(truth) == 2*N-3
    assert all(np.allclose(r["xor_rates"],truth[key(r["split_side"])],atol=1e-12) for r in results)
    # Forward simulation uses Poisson counts for individual substitution types.
    rng = np.random.default_rng(24111)
    n = 250000
    var = .8
    R = rng.wald(1.,1/var,n)
    seq = {7: np.where(R > 1., 0, 2)}  # root state depends on the site rate
    for (u,v,_), coeff in zip(EDGES,intensity):
        delta = np.zeros(n,dtype=int)
        for increment,x in enumerate(coeff,1):
            delta ^= (rng.poisson(x*R)%2)*increment
        seq[v] = seq[u]^delta
    path = tmp/"kimura.fa"
    chars = np.array(list("ACGT"))
    path.write_text("".join(f">{i}\n{''.join(chars[seq[i]])}\n" for i in range(N)))
    report = run_cli(path,"--model","k3p","--rates","inverse-gaussian","--shape-bounds",.2,2.)
    assert splits_from_newick(report["tree"]) == splits_from_newick(tree)
    worst = max(np.max(abs(np.array(r["xor_rates"])-truth[key(r["split_side"])])) for r in report["k3p_edges"])
    assert abs(report["variance"]-var)<.35 and worst < .06, (report["variance"], worst)
    print(f"K3P, {n} sites: all splits, fitted variance {report['variance']:.5f} (true {var}), max edge component error {worst:.5f}")
    for sites in (5000, 50000) if replicates else ():
        scores, exact = [], 0
        for seed in range(replicates):
            random = np.random.default_rng(84300+seed)
            R = random.wald(1.,1/var,sites)
            seq = {7: np.where(R > 1., 0, 2)}
            for (u,v,_), coeff in zip(EDGES,intensity):
                delta = np.zeros(sites,dtype=int)
                for increment,x in enumerate(coeff,1):
                    odd = random.random(sites) < -np.expm1(-2*x*R)/2
                    delta ^= odd.astype(int)*increment
                seq[v] = seq[u]^delta
            signs = np.array([1.,1.,-1.,-1.])[np.array([seq[i] for i in range(N)])]
            raw = signs @ signs.T / sites
            sim = np.clip(raw, .5/(sites+1),1-.5/(sites+1))
            np.fill_diagonal(sim,1.)
            estimate = rate_models.fit(sim,FULL,"inverse-gaussian",(.2,2.),9,quartet_loss)[0]["parameter"]
            scores.append(estimate)
            fitted = neighbor_joining(rate_models.inverse(sim,"inverse-gaussian",estimate),NAMES)[0]
            exact += splits_from_newick(fitted) == splits_from_newick(tree)
        print(f"K3P replicates, {sites} sites: topology {exact}/{replicates}, "
              f"variance quartiles {np.round(np.quantile(scores,[.25,.5,.75]),3)}")
    # Exercise both new spectral and inverse-law paths through their FASTA interface.
    for model,family in (("shared-slow","invariant"), ("gtr","weibull"), ("f81","lognormal"),
                         ("binary-contrast", "inverse-gaussian"), ("commuting", "inverse-gaussian")):
        partition = ["--positive-states","AC"] if model == "binary-contrast" else []
        out = run_cli(path,"--model",model,"--rates",family,"--grid-size",5,*partition)
        assert out["complete_columns"] == n and out["tree"].endswith(";")
        assert (out["generator"] is None) == (model in ("shared-slow", "binary-contrast", "commuting"))
        if model == "commuting":
            assert len(out["commuting_edges"]) == len(EDGES)
        if model == "binary-contrast":
            assert splits_from_newick(out["tree"]) == splits_from_newick(tree)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--replicates", type=int, default=0)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        invariant_placements()
        rate_checks(Path(temp))
        shared_slow()
        commuting_population()
        directed_contrast()
        kimura(Path(temp),args.replicates)
    print("Extended model verification passed.")
