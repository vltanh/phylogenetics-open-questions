"""Independent ordered-cell, analytic birth/death, and MCMC checks."""

from itertools import product
from math import exp, factorial, isclose, log, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))

from poisson_blocks import (
    GAP, Atom, Block, Cell, Events, Model, Shock, Tree, log_likelihood,
    ordered_log_likelihood, profile, proposal_count, rearrange_columns, sample,
    singleton_alignment,
)


def poisson(n, mean):
    return exp(-mean)*mean**n/factorial(n) if n >= 0 else 0.


def check_original_pip():
    tree = Tree((-1,0,0),(0.,.7,1.6))
    rate, death = 1.4,.8
    model = Model(tree,1,rate,death,0.)
    x,y = (exp(-death*t) for t in tree.duration[1:])
    eta = rate/death
    weights = {
        (0,0):eta*x*y,
        (0,GAP):eta*x*(1.-y)+eta*(1.-x),
        (GAP,0):eta*y*(1.-x)+eta*(1.-y),
    }
    for k in range(5):
        for columns in product(weights,repeat=k):
            actual = exp(log_likelihood(model,columns,Events()))
            expected = exp(-sum(weights.values()))*prod(weights[col] for col in columns)/factorial(k)
            assert isclose(expected,actual,rel_tol=1e-12,abs_tol=1e-15)


def check_one_tip_shock():
    T, cut, width = 1.7,.45,.4
    model = Model(Tree((-1,0),(0.,T)),1,1.8,.7,0.)
    events = Events((Shock(1,cut,.1,.1+width),),())
    mean = model.point_rate/model.death_rate * (1-width*exp(-model.death_rate*(T-cut)))
    for n in range(9):
        assert isclose(exp(log_likelihood(model,((0,),)*n,events)),poisson(n,mean),rel_tol=1e-12)


def check_asymmetric_shock():
    tree = Tree((-1,0,0),(0.,1.2,.8))
    rate, death = 1.4,.8
    model = Model(tree,1,rate,death,0.)
    events = Events((Shock(1,.3,0.,.4),),())
    x,y = (exp(-death*t) for t in tree.duration[1:])
    eta = rate/death
    unshocked = {
        (0,0):eta*x*y,
        (0,GAP):eta*x*(1.-y)+eta*(1.-x),
        (GAP,0):eta*y*(1.-x)+eta*(1.-y),
    }
    shocked = {(0,0):0., (0,GAP):eta*(1-exp(-death*.9)), (GAP,0):eta}
    total = .4*sum(shocked.values())+.6*sum(unshocked.values())
    for k in range(4):
        for columns in product(unshocked,repeat=k):
            expected = 0.
            for t in range(k+1):
                first = prod(.4*shocked[c] for c in columns[:t])/factorial(t)
                last = prod(.6*unshocked[c] for c in columns[t:])/factorial(k-t)
                expected += first*last
            expected *= exp(-total)
            assert isclose(exp(log_likelihood(model,columns,events)),expected,rel_tol=1e-12)


def check_block_track():
    T,start,cut = 1.5,.3,.75
    mu, lam, track = .6,1.1,.9
    model = Model(Tree((-1,0),(0.,T)),1,lam,mu,0.,track_point_rate=track)
    width = .55-.2
    shock = Shock(1,cut,.2,.55)
    block = Block(1,start,.77,3,(shock,))
    events = Events((),(block,))
    s = exp(-mu*(T-start))
    # Cut kills the first two atoms at y=1/4 and y=1/2; the third
    # can die independently. New track cells grow after the shock.
    track_mean = (1-width)*(1-s) + width*(1-exp(-mu*(T-cut)))
    mean = (lam+track*track_mean)/mu
    for n in range(9):
        expected = (1-s)*poisson(n,mean)+s*poisson(n-1,mean)
        assert isclose(exp(log_likelihood(model,((0,),)*n,events)),expected,rel_tol=1e-12)


def check_rare_atom_extinction():
    death = 1e-20
    model = Model(Tree((-1, 0), (0., 1.)), 1, death, death, 0.)
    block = Block(1, .5, .7, 2)
    _, atom = profile(model, ((0,),), (None, None), block)
    assert isclose(atom.log_empty_probability, log(death / 2), abs_tol=1e-12)


def check_split_interval_forward():
    rng = Random(44)
    for n in range(6):
        for _ in range(12):
            parts = []
            for i in range(5):
                if rng.random() < .55:
                    weights = [rng.uniform(.1,1.) for _ in range(n)]
                    mass = rng.uniform(.3,2.)
                    parts.append(Cell(tuple(map(log,weights)),mass))
                else:
                    weights = [rng.uniform(.02,.2) for _ in range(n)]
                    parts.append(Atom(tuple(map(log,weights)),log(.6)))
            expected = 0.
            allocations = [range(n+1) if isinstance(p, Cell) else (0,1) for p in parts]
            for selected in product(*allocations):
                if sum(selected) != n:
                    continue
                weight,start = 1.,0
                for count,part in zip(selected,parts):
                    if isinstance(part, Cell):
                        weight *= exp(-part.nonempty_mass+sum(part.log_intensities[start:start+count]))/factorial(count)
                    else:
                        weight *= exp(part.log_nonempty_probabilities[start] if count else part.log_empty_probability)
                    start += count
                expected += weight
            assert isclose(exp(ordered_log_likelihood(parts,n)),expected,rel_tol=2e-12,abs_tol=1e-15)


def every_alignment(rows):
    if all(not row for row in rows):
        yield ()
        return
    active = [i for i,row in enumerate(rows) if row]
    for mask in range(1,1<<len(active)):
        selected = {i for bit,i in enumerate(active) if mask & (1<<bit)}
        col = tuple(row[0] if i in selected else GAP for i,row in enumerate(rows))
        next_rows = tuple(row[1:] if i in selected else row for i,row in enumerate(rows))
        for suffix in every_alignment(next_rows):
            yield (col,)+suffix


def check_alignment_kernels():
    rows = ((0,0),(1,0),(1,1))
    alignments = set(every_alignment(rows))
    initial = singleton_alignment(rows)
    pending = [initial]
    seen = {initial}
    while pending:
        a = pending.pop()
        degree = proposal_count(a)
        moves = set()
        for rank in range(degree):
            move = rearrange_columns(a,rank)
            assert move in alignments
            reverse = [rearrange_columns(move,j) for j in range(proposal_count(move))]
            assert reverse.count(a) == 1
            assert move not in moves
            moves.add(move)
            if move not in seen:
                pending.append(move)
                seen.add(move)
    assert seen == alignments
    return len(seen)


def check_posterior_empty_tip():
    T,mu,beta = 1.4,.9,1.9
    model = Model(Tree((-1,0),(0.,T)),1,1.2,mu,0.,block_rate=beta,block_stop=1.)
    integral = T-2*(1-exp(-mu*T))/mu + (1-exp(-2*mu*T))/(2*mu)
    exact_zero = exp(-beta*integral)
    trace = list(sample(model,(),45000,fraction=.6,seed=414))[1000:]
    posterior_zero = sum(not events.blocks for _,events in trace)/len(trace)
    assert abs(posterior_zero-exact_zero) < .025
    return posterior_zero, exact_zero


if __name__ == '__main__':
    check_original_pip()
    check_one_tip_shock()
    check_asymmetric_shock()
    check_block_track()
    check_rare_atom_extinction()
    check_split_interval_forward()
    count = check_alignment_kernels()
    got,want = check_posterior_empty_tip()
    print('121 baseline PIP likelihoods, 58 analytic shock/track likelihoods, 72 direct allocations')
    print(f'{count} alignments connected by inverse moves; posterior P(no blocks) {got:.4f}, exact {want:.4f}')
