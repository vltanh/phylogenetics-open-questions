"""Independent checks of a two-state exact phylo-HMM fit."""

from fractions import Fraction as F
from itertools import product
from math import prod

from model import Model


def fixture():
    return Model(
        (-1,0,0),
        [[F(3,5),F(2,5)], [F(1,2),F(1,2)], [F(2,3),F(1,3)]],
        [[[F(2,5),F(1,5)],[F(1,10),F(3,10)]],
         [[F(1,2),F(1,10)],[F(1,6),F(7,30)]]],
        (0,1), [F(1,3),F(2,3)], [[F(3,4),F(1,4)],[F(1,5),F(4,5)]],
    )


def direct_hidden_paths(model, observations):
    q = model.q
    total = F(0)
    classmass = [[F(0)]*model.k for _ in observations]
    switches = [[F(0)]*model.k for _ in model.initial]
    root = [F(0)]*q
    edges = [[[F(0)]*q for _ in range(q)] for _ in model.joints]
    dep = [[F(0)]*q for _ in model.parent]
    for classes in product(range(model.k),repeat=len(observations)):
        hmm = model.initial[classes[0]]*prod(
            model.switch[a][b] for a,b in zip(classes,classes[1:])
        )
        trajectories = []
        for obs,c in zip(observations,classes,strict=True):
            site = []
            count = 2*model.depths[c]+1
            for states in product(range(q),repeat=model.n):
                if any(a is not None and a != b for a,b in zip(obs,states,strict=True)):
                    continue
                pieces = []
                for v in range(1,model.n):
                    u = model.parent[v]
                    possible = []
                    for hidden in product(range(q),repeat=count-1):
                        path = (states[u],*hidden,states[v])
                        weights = []
                        jumps = []
                        for j,(a,b) in enumerate(zip(path,path[1:])):
                            if j % 2 == 0:
                                weights.append(model.joints[v-1][a][b]/model.marginals[u][a])
                                jumps.append((v,a,b,u,a))
                            else:
                                weights.append(model.joints[v-1][b][a]/model.marginals[v][a])
                                jumps.append((v,b,a,v,a))
                        possible.append((prod(weights),jumps))
                    pieces.append(possible)
                for all_edges in product(*pieces):
                    site.append((model.marginals[0][states[0]]*prod(w for w,_ in all_edges),
                                 states[0], [event for _,events in all_edges for event in events]))
            trajectories.append(site)
        for all_sites in product(*trajectories):
            mass = hmm*prod(w for w,_,_ in all_sites)
            total += mass
            for a, b in zip(classes, classes[1:]):
                switches[a][b] += mass
            for i, (_, a, events) in enumerate(all_sites):
                classmass[i][classes[i]] += mass
                root[a] += mass
                for edge, a, b, vertex, source in events:
                    edges[edge-1][a][b] += mass
                    dep[vertex][source] += mass
    return (total, [[v/total for v in r] for r in classmass],
            [[v/total for v in r] for r in switches], [v/total for v in root],
            [[[v/total for v in r] for r in a] for a in edges], [[v/total for v in r] for r in dep])


def main():
    model = fixture()
    likelihood_cases = 0
    comparisons = 0
    for observations in product(((None,0,0),(None,0,1),(None,1,0),(None,1,1)),repeat=2):
        exact = model.evaluate(observations)
        direct = direct_hidden_paths(model, observations)
        assert exact == direct
        likelihood_cases += 1
        comparisons += 2*2+2*2+2+2*2*2+3*2

    orientation_cases = 0
    for c, matrices in enumerate(model.products()):
        for assignment in product(range(model.q),repeat=model.n):
            a,b,d = assignment
            e = model.marginals[0][a]*matrices[1][a][b]*matrices[2][a][d]
            alt_root = model.marginals[1][b]
            # Rebuild an odd chain from the rerooted edge joint table.
            reversed_model = Model(
                (-1,0,1),
                [model.marginals[1],model.marginals[0],model.marginals[2]],
                [[list(col) for col in zip(*model.joints[0],strict=True)],model.joints[1]],
                model.depths,model.initial,model.switch,
            )
            reversed_matrices = reversed_model.products()[c]
            rerooted = alt_root*reversed_matrices[1][b][a]*reversed_matrices[2][a][d]
            assert e == rerooted
            orientation_cases += 1

    q0, q1 = model.products()
    for v in (1,2):
        det0 = q0[v][0][0]*q0[v][1][1]-q0[v][0][1]*q0[v][1][0]
        det1 = q1[v][0][0]*q1[v][1][1]-q1[v][0][1]*q1[v][1][0]
        marg = model.marginals
        factor = marg[0][0]*marg[0][1]/(marg[v][0]*marg[v][1])
        assert det1 == det0**3 * factor

    data = [(None,0,0),(None,0,1),(None,1,1),(None,0,1)]
    base = model.evaluate(data,counts=False)
    improved, result = model.fit_step(data)
    assert improved.evaluate(data,counts=False) == result > base
    print(f"{likelihood_cases} exhaustive likelihoods, {comparisons} posterior count comparisons, "
          f"{orientation_cases} rerooted assignment checks, two contraction checks, and a strict fit step.")


if __name__ == "__main__":
    main()
