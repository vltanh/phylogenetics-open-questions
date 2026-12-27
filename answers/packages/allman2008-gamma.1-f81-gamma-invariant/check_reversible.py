"""Independent pruning/quadrature checks and reproducible short-alignment examples."""
import argparse

import numpy as np
from scipy.linalg import expm
from scipy.special import roots_genlaguerre

from infer_reversible import MODELS, confidence_floor, decode, fit_quartet, generator, pattern_law


def integrated_pruning(pi, rates, p, alpha, lengths):
    q = generator(pi, rates)
    output = np.zeros((4,)*4)
    nodes, weights = roots_genlaguerre(64, alpha-1)
    for r, weight in zip(nodes/alpha, weights/weights.sum()):
        a, b, c, d, e = [expm(q*r*length) for length in lengths]
        output += weight*np.einsum('x,xa,xb,xy,yc,yd->abcd', pi, a, b, e, c, d)
    output *= 1-p
    idx = np.arange(4)
    output[idx, idx, idx, idx] += p*pi
    return output


def exceptional(pi, w):
    w = w / np.sqrt(pi @ (w*w))
    assert abs(pi @ w) < 1e-14 and abs(pi @ (w**3)) < 1e-14
    z = w*w-1
    z /= np.sqrt(pi @ (z*z))
    weighted = np.column_stack([np.ones(4), w, z]) * np.sqrt(pi[:, None])
    t = np.linalg.svd(weighted.T)[2][-1] / np.sqrt(pi)
    basis = np.column_stack([z, t])

    def form(f):
        h = basis.T @ ((pi*f)[:, None]*basis)
        return h[np.triu_indices(2)]

    eye, b, u, v = map(form, [np.ones(4), w, z, t])
    nuisance = np.outer(b, b)
    columns = [np.outer(eye, eye).ravel(), (np.outer(u, u)+np.outer(v, v)).ravel()]
    if np.linalg.norm(nuisance) > 1e-10:
        columns.append(nuisance.ravel())
    assert np.linalg.matrix_rank(np.column_stack(columns), tol=1e-9) == len(columns)
    # Distinct rates 1 and 1.1 with w the simple mode; normalize using generator().
    exchange = (1-.1*np.outer(w, w))[np.triu_indices(4, 1)]
    lengths = np.array([.1, .1, .1, .1, .2])
    law = pattern_law(pi, exchange, .21, 1.2, lengths)
    target = integrated_pruning(pi, exchange, .21, 1.2, lengths)
    np.testing.assert_allclose(law, target, atol=1e-13, rtol=1e-11)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--examples', action='store_true')
    args = parser.parse_args()
    worst = 0.
    for model, (code, composition) in MODELS.items():
        n = {'free': 3, 'gc': 1, 'equal': 0}[composition]
        m = 1 if code == 'F84' else len(set(code))-1
        theta = np.r_[.19, np.log(.8), .08, .13, .2, .25, .12, np.linspace(-.6, .8, n+m)]
        params = decode(theta, model)
        law = pattern_law(*params)
        error = np.max(np.abs(law - integrated_pruning(*params)))
        worst = max(worst, error)
        assert error < 2e-13 and abs(law.sum()-1) < 1e-13 and np.min(law) > 0
    star = (np.full(4, .25), np.ones(6), 0., 1.2, [.1]*4+[0.])
    star_law = pattern_law(*star)
    np.testing.assert_allclose(star_law, integrated_pruning(*star), atol=2e-14)
    np.testing.assert_allclose(star_law, star_law.transpose(0, 2, 1, 3), atol=2e-14)
    single = np.zeros((4,)*4)
    single[0, 0, 0, 0] = 1
    np.testing.assert_allclose(confidence_floor(single, .05), np.log(.05/256), atol=1e-12)
    exceptional(np.array([.2,.2,.3,.3]), np.array([1.,-1.,2.,-2.]))
    exceptional(np.array([.2,.2,.25,.35]), np.array([1.,-1.,0.,0.]))
    print(f'{len(MODELS)} named models, max absolute cell error {worst:.3g}; both exceptional cases passed')
    if args.examples:
        pi = np.array([.30,.20,.18,.32])
        rates = np.array([1.,2.5,.8,1.2,3.,.7])
        law = pattern_law(pi, rates, .2, 1.3, [.08,.15,.11,.18,.14])
        rng = np.random.default_rng(20261128)
        for sites in (500, 1000):
            sample = rng.multinomial(sites, law.ravel()).reshape((4,)*4)
            fits = fit_quartet(sample, list('ABCD'), 'GTR')
            fit = fits[0]
            print(sites, ''.join(fit['split_order']), 'p', round(fit['p'],4),
                  'alpha', round(fit['alpha'],4), 'logL gap',
                  round(fit['log_likelihood']-fits[1]['log_likelihood'],3),
                  'converged', fit['converged'], 'bounds', fit['bound_indices'])


if __name__ == '__main__':
    main()
