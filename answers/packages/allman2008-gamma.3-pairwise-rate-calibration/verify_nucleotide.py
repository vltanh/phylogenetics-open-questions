"""Check named substitution models against full 64-pattern tripod probabilities."""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

import nucleotide
from infer_covarion import Clock, ResetClock, invert_modes, nucleotide_predictions, pattern_score


def generator(pi, exchange):
    q = exchange * pi[None,:]
    np.fill_diagonal(q, 0.)
    np.fill_diagonal(q, -q.sum(axis=1))
    root = np.sqrt(pi)
    return q/np.linalg.eigvalsh(-root[:,None]*q/root[None,:])[1]


def full_patterns(q, pi, hidden, weights, speeds, limbs):
    """Direct pruning in joint hidden-state by nucleotide coordinates."""
    n = len(weights)
    joint = np.kron(hidden, np.eye(4)) + np.kron(np.diag(speeds), q)
    marginalize = np.tile(np.eye(4), (n,1))
    arms = [expm(t*joint) @ marginalize for t in limbs]
    moving = np.einsum('i,ix,iy,iz->xyz', np.kron(weights,pi), *arms)
    root = np.sqrt(weights)
    eig, vec = np.linalg.eigh(np.diag(speeds) - root[:,None]*hidden/root[None,:])
    static = np.zeros((4,4,4))
    for rate, mass in zip(eig, (root@vec)**2):
        arm = [expm(t*rate*q) for t in limbs]
        static += mass * np.einsum('i,ix,iy,iz->xyz', pi, *arm)
    return moving, static


def examples():
    for model, pi, ar, ay in [
            ("t92", [.15,.35,.35,.15], .45, .45),
            ("hky85", [.34,.13,.19,.34], 3., 3.),
            ("hky85", [.25]*4, 4., 4.),
            ("tn93", [.37,.14,.21,.28], .35, 2.8),
            ("tn93", [.19,.28,.23,.30], 1., 1.)]:
        exchange = np.ones((4,4))
        exchange[0,2] = exchange[2,0] = ar
        exchange[1,3] = exchange[3,1] = ay
        yield model, np.array(pi), exchange
    # All three nonstationary characters of this symmetric K3P example have zero skew.
    yield "gtr", np.ones(4)/4, np.array([[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]])
    yield "gtr", np.array([.12,.26,.35,.27]), np.array([[0,1,3,.3],[1,0,2,4],[3,2,0,.5],[.3,4,.5,0]])


def refitted_static_check(clock, sectors, q, pi, model, arm):
    """Refit a different static matrix to one full pair, then compare a tripod."""
    basis = nucleotide.contrast_basis(pi,model,"ACGT")
    f = basis / np.sqrt(pi)[:,None]
    third = pi @ (f**3)
    index = int(np.argmax(abs(third)))
    if abs(third[index]) < 1e-12:
        return False
    contrast = f[:,index]
    root = np.sqrt(pi)
    decay = np.diag(basis.T @ (-root[:,None]*q/root[None,:]) @ basis)
    target_mode = decay[index]
    pair = arm[:2].sum()
    observed = [clock.similarity(pair,g) for g in decay]
    rival = np.array([brentq(lambda c: clock.similarity(c*pair,target_mode)-v,
                             0., 100.) for v in observed])
    qr = (-(basis*rival) @ basis.T)*root[None,:]/root[:,None]
    assert (qr[~np.eye(4,dtype=bool)]>-1e-11).all()
    assert np.linalg.norm(qr@contrast+contrast)<1e-10
    static = np.zeros((4,4,4))
    for mass, hidden, weights, speeds in sectors:
        # Static effective rates are obtained in the selected contrast.
        _, law = full_patterns(qr,pi,hidden,weights,target_mode*speeds,arm)
        static += mass*law
    switching = sum(mass*full_patterns(q,pi,h,w,r,arm)[0] for mass,h,w,r in sectors)
    np.testing.assert_allclose(switching.sum(axis=2),static.sum(axis=2),atol=1e-12)
    products = np.einsum("i,j,k->ijk",contrast,contrast,contrast)
    target = clock.similarity(arm.sum(),target_mode)
    np.testing.assert_allclose((static*products).sum()/third[index], target, atol=2e-12)
    assert (switching*products).sum()/third[index] > target+1e-7
    return not np.allclose(qr, q/target_mode)


def verify():
    xyz = np.indices((4,4,4))
    limbs = np.array([[.17,.51,.86], [.42,.42,.42]])
    p, k = .37, 1.2
    w = np.array([1-p,p])
    h = k*(np.tile(w,(2,1))-np.eye(2))
    r = np.array([0.,1/p])
    permanent = np.array([.4,1.6])
    redraw = np.array([.25,1.75])
    wh = np.ones(2)/2
    reset = k*(np.tile(wh,(2,1))-np.eye(2))
    clocks = [
        (Clock(p,k,permanent,wh), [(.5,h,w,r*x) for x in permanent]),
        (ResetClock(k,redraw,wh,.64), [(.64,reset,wh,redraw),(.36,reset*0,wh,redraw)])]
    comparisons = 0
    distinct_rivals = 0
    max_error = 0.
    for model, pi, exchange in examples():
        q = generator(pi,exchange)
        score = pattern_score(*xyz,pi)
        hstate = np.eye(4)/pi[:,None]-1
        literal = np.einsum('s,sx,sy,sz->xyz',pi,hstate,hstate,hstate)
        np.testing.assert_allclose(score,literal,atol=1e-13)
        for clock, sectors in clocks:
            pred = nucleotide_predictions(clock, pi, q, limbs)
            if model in nucleotide.NAMED:
                distinct_rivals += refitted_static_check(clock,sectors,q,pi,model,limbs[0])
                perm = np.array([2,3,0,1])
                alphabet = "GTAC"
                ppi = pi[perm]
                np.testing.assert_allclose(ppi,nucleotide.frequencies(ppi,model,alphabet))
                basis = nucleotide.contrast_basis(ppi,model,alphabet)
                sq = -np.sqrt(ppi)[:,None]*q[np.ix_(perm,perm)]/np.sqrt(ppi)[None,:]
                decays = np.diag(basis.T@sq@basis)
                ref = np.array([clock.similarity(.48,g) for g in decays])
                inverted, clips = invert_modes(clock,.48,ref,10**8)
                est, factor, params = nucleotide.named_generator(inverted,ppi,model,alphabet)
                assert clips == 0
                np.testing.assert_allclose(est*factor,q[np.ix_(perm,perm)],atol=2e-10)
            for i, arm in enumerate(limbs):
                actual = np.zeros(2)
                for mass, hidden, weights, speeds in sectors:
                    dlaw, slaw = full_patterns(q,pi,hidden,weights,speeds,arm)
                    np.testing.assert_allclose([dlaw.sum(),slaw.sum()],[1.,1.],atol=2e-14)
                    actual += mass*np.array([(dlaw*score).sum(),(slaw*score).sum()])
                numerical = np.array([pred[0][i],pred[1][i]])
                max_error = max(max_error, abs(actual-numerical).max())
                np.testing.assert_allclose(numerical,actual,rtol=2e-11,atol=2e-12)
                assert actual[0]>actual[1]+1e-8
                comparisons += 1
    assert distinct_rivals >= 6
    print(f"{distinct_rivals} distinct static generators matched a full pair and failed the contrast tripod.")
    print(f"{comparisons} full-pattern comparisons passed. Maximum absolute error {max_error:.2g}.")


if __name__ == "__main__":
    verify()
