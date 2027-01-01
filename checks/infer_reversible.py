"""Fit a stationary DNA quartet with a shared continuous gamma rate and invariant sites."""
import argparse
import json

import numpy as np
from mpmath import mp
from scipy.optimize import minimize
from scipy.special import softmax

from infer_quartet import PATTERNS, SPLITS, counts_from_file

# Exchangeability order AC, AG, AT, CG, CT, GT. The last class fixes the scale.
MODELS = {
    'JC69': ('000000', 'equal'), 'F81': ('000000', 'free'),
    'K80': ('010010', 'equal'), 'K81': ('012210', 'equal'),
    'HKY85': ('010010', 'free'), 'T92': ('010010', 'gc'),
    'TN93': ('010020', 'free'), 'TNE': ('010020', 'equal'),
    'F84': ('F84', 'free'), 'K81U': ('012210', 'free'),
    'SYM': ('012345', 'equal'), 'GTR': ('012345', 'free'),
    'TVM': ('012314', 'free'), 'TVME': ('012314', 'equal'),
}
for _name, _code in [('TIM', '012230'), ('TIM2', '010232'), ('TIM3', '012032')]:
    MODELS[_name] = (_code, 'free')
    MODELS[_name + 'E'] = (_code, 'equal')
for _name, _code in [('TPM2', '010212'), ('TPM3', '012012')]:
    MODELS[_name] = (_code, 'equal')
    MODELS[_name + 'U'] = (_code, 'free')
ALIASES = {'JC': 'JC69', 'K2P': 'K80', 'K3P': 'K81', 'HKY': 'HKY85', 'TRN': 'TN93'}


def generator(pi, exchange):
    q = np.zeros((4, 4))
    q[np.triu_indices(4, 1)] = exchange
    q = (q + q.T) * pi
    np.fill_diagonal(q, -q.sum(axis=1))
    return q / (-pi @ q.diagonal())


def pattern_law(pi, exchange, p, shape, lengths):
    """All 256 cells in split order 12|34; physical lengths conditional on a variable site."""
    root = np.sqrt(pi)
    q = generator(pi, exchange)
    values, vectors = np.linalg.eigh(-root[:, None] * q / root)
    values[0] = 0.0
    basis = vectors / root[:, None]
    dual = pi[:, None] * basis
    products = np.einsum('xi,xj,xm->ijm', dual, basis, basis)
    spans = np.zeros((4, 4, 4, 4, 4))
    for axis, length in enumerate(lengths):
        dims = [1] * 5
        dims[axis] = 4
        spans += values.reshape(dims) * length
    variable = np.exp(-shape * np.log1p(spans / shape))
    moments = np.einsum('ijm,klm,ijklm->ijkl', products, products, variable)
    cells = moments
    for axis in range(4):
        cells = np.tensordot(dual, cells, axes=(1, axis))
        cells = np.moveaxis(cells, 0, axis)
    cells *= 1 - p
    idx = np.arange(4)
    cells[idx, idx, idx, idx] += p * pi
    return cells


def decode(params, model):
    code, composition = MODELS[model]
    p, log_shape = params[:2]
    lengths = params[2:7]
    offset = 7
    if composition == 'free':
        pi = softmax(np.r_[params[offset:offset+3], 0.])
        offset += 3
    elif composition == 'gc':
        gc = softmax([params[offset], 0.])[0]
        pi = np.array([1-gc, gc, gc, 1-gc]) / 2
        offset += 1
    else:
        pi = np.full(4, .25)
    if code == 'F84':
        purine = pi[0] + pi[2]
        pyrimidine = 1 - purine
        kappa = min(purine, pyrimidine) * np.expm1(params[offset])
        exchange = np.array([1., 1+kappa/purine, 1., 1., 1+kappa/pyrimidine, 1.])
    else:
        rates = np.exp(np.r_[params[offset:], 0.])
        exchange = rates[[int(i) for i in code]]
    return pi, exchange, p, np.exp(log_shape), lengths


def fit_split(counts, model, starts, maxiter):
    code, composition = MODELS[model]
    composition_df = {'free': 3, 'gc': 1, 'equal': 0}[composition]
    exchange_df = 1 if code == 'F84' else len(set(code)) - 1
    bounds = ([(0., .995), (-5., 6.)] + [(1e-5, 10.)]*4 + [(0., 10.)]
              + [(-7., 7.)]*(composition_df + exchange_df))
    sites = sum(int(n) for n in counts.flat)
    weights = counts.astype(float) / float(sites)
    positive = weights > 0

    def loss(theta):
        cells = pattern_law(*decode(theta, model))[positive]
        return -weights[positive] @ np.log(np.maximum(cells, 1e-300))

    best = None
    for i in range(starts):
        init = np.zeros(len(bounds))
        init[:2] = (0.05 if i % 2 == 0 else .35, (0., -1., 1.)[i % 3])
        init[2:7] = [.15, .15, .15, .15, .08]
        result = minimize(loss, init, bounds=bounds, method='L-BFGS-B',
                          options={'maxiter': maxiter, 'ftol': 1e-12, 'gtol': 1e-7})
        if best is None or result.fun < best.fun:
            best = result
    pi, exchange, p, shape, lengths = decode(best.x, model)
    return dict(log_likelihood=float(-best.fun * sites), p=p, alpha=shape,
                pi=pi.tolist(), exchangeabilities=exchange.tolist(), lengths=lengths.tolist(),
                converged=bool(best.success), termination=str(best.message),
                bound_indices=[j for j, (v, (lo, hi)) in enumerate(zip(best.x, bounds))
                               if min(abs(v-lo), abs(v-hi)) < 1e-6])


def fit_quartet(counts, names, model, starts=2, maxiter=300):
    fits = []
    for order in SPLITS:
        fit = fit_split(counts.transpose(order), model, starts, maxiter)
        fit['split_order'] = [names[i] for i in order]
        fits.append(fit)
    return sorted(fits, key=lambda fit: -fit['log_likelihood'])


def confidence_floor(counts, delta):
    """Likelihood floor for a simultaneous iid parameter confidence set."""
    totals = [int(n) for n in counts.flat]
    n = sum(totals)
    with mp.workdps(32 + len(str(n))):
        half = mp.mpf('0.5')
        prior = counts.size * half
        result = mp.log(delta) + mp.loggamma(prior) - mp.loggamma(n + prior)
        result += mp.fsum(mp.loggamma(k+half)-mp.loggamma(half) for k in totals if k)
        return float(np.nextafter(float(result), -np.inf))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--model', type=str.upper, default='GTR', choices=sorted(MODELS | ALIASES))
    parser.add_argument('--starts', type=int, choices=(1, 2, 3, 4, 5, 6), default=2)
    parser.add_argument('--maxiter', type=int, default=300)
    parser.add_argument('--delta', type=float, default=.05)
    args = parser.parse_args()
    if not 0 < args.delta < 1:
        parser.error('--delta must be between zero and one')
    if args.maxiter < 1:
        parser.error('--maxiter must be positive')
    names, table = counts_from_file(args.input)
    counts = np.array([table[key] for key in PATTERNS]).reshape((4,)*4)
    model = ALIASES.get(args.model, args.model)
    fits = fit_quartet(counts, names, model, args.starts, args.maxiter)
    print(json.dumps(dict(model=model, sites=sum(table.values()), fits=fits,
                          confidence_level=1-args.delta,
                          confidence_log_likelihood_floor=confidence_floor(counts, args.delta)), indent=2))


if __name__ == '__main__':
    main()
