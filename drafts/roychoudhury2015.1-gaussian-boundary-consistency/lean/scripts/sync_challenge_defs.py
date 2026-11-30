#!/usr/bin/env python3
"""Generate or check the independent statements; never invokes Lean."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS'
END = '-- END SHARED DEFINITIONS'
TARGETS = {'scalar_gap_nonneg': 'Lemma 1: scalar barrier — scalar gap nonneg', 'scalar_gap_zero_iff': 'Lemma 1: scalar barrier — scalar gap zero iff', 'sqrt_gap': 'Lemma 1: scalar barrier — sqrt gap', 'sqrt_deviation': 'Lemma 1: scalar barrier — sqrt deviation', 'eigenvalue_deviation': 'Lemma 1: scalar barrier — eigenvalue deviation', 'eigenvalue_interval': 'Lemma 1: scalar barrier — eigenvalue interval', 'scalar_sublevel_bounds': 'Lemma 1: scalar barrier — scalar sublevel bounds', 'spectral_bound_tendsto': 'Lemma 1: scalar barrier — spectral bound tendsto', 'stein_spectral': 'Lemma 2: exact Gaussian algebra and approximate minima — stein spectral', 'stein_nonneg': 'Lemma 2: exact Gaussian algebra and approximate minima — stein nonneg', 'eigenvalue_gap_le': 'Lemma 2: exact Gaussian algebra and approximate minima — eigenvalue gap le', 'sqrt_positive': 'Lemma 2: exact Gaussian algebra and approximate minima — sqrt positive', 'whitened_positive': 'Lemma 2: exact Gaussian algebra and approximate minima — whitened positive', 'whitened_trace': 'Lemma 2: exact Gaussian algebra and approximate minima — whitened trace', 'whitened_det': 'Lemma 2: exact Gaussian algebra and approximate minima — whitened det', 'quadratic_nonneg': 'Lemma 2: exact Gaussian algebra and approximate minima — quadratic nonneg', 'excess_decomposition': 'Lemma 2: exact Gaussian algebra and approximate minima — excess decomposition', 'gaussian_excess_nonneg': 'Lemma 2: exact Gaussian algebra and approximate minima — gaussian excess nonneg', 'approximate_minimum_exists': 'Lemma 2: exact Gaussian algebra and approximate minima — approximate minimum exists', 'likelihood_certificate': 'Theorem 3: observable likelihood certificate — likelihood certificate', 'likelihood_eigenvalue_certificate': 'Theorem 3: observable likelihood certificate — likelihood eigenvalue certificate', 'likelihood_eigenvalue_sublevel': 'Theorem 3: observable likelihood certificate — likelihood eigenvalue sublevel', 'spectral_entry_bound': 'Theorem 3: observable likelihood certificate — spectral entry bound', 'likelihood_entry_certificate': 'Theorem 3: observable likelihood certificate — likelihood entry certificate', 'covariance_reconstruction': 'Theorem 3: observable likelihood certificate — covariance reconstruction', 'mean_coordinate_bound': 'Theorem 3: observable likelihood certificate — mean coordinate bound', 'excess_at_truth_tendsto': 'Theorem 4: deterministic and almost-sure moment consistency — excess at truth tendsto', 'inverse_tendsto': 'Theorem 4: deterministic and almost-sure moment consistency — inverse tendsto', 'sqrt_tendsto': 'Theorem 4: deterministic and almost-sure moment consistency — sqrt tendsto', 'whitened_tendsto': 'Theorem 4: deterministic and almost-sure moment consistency — whitened tendsto', 'covariance_consistency': 'Theorem 4: deterministic and almost-sure moment consistency — covariance consistency', 'mean_consistency': 'Theorem 4: deterministic and almost-sure moment consistency — mean consistency', 'ae_moment_consistency': 'Theorem 4: deterministic and almost-sure moment consistency — ae moment consistency', 'clade_covariance_psd': 'Theorem 5: concrete covariance-cone and tree-distance geometry — clade covariance psd', 'clade_trace': 'Theorem 5: concrete covariance-cone and tree-distance geometry — clade trace', 'weight_le_trace': 'Theorem 5: concrete covariance-cone and tree-distance geometry — weight le trace', 'clade_covariance_continuous': 'Theorem 5: concrete covariance-cone and tree-distance geometry — clade covariance continuous', 'clade_distance_identity': 'Theorem 5: concrete covariance-cone and tree-distance geometry — clade distance identity', 'covariance_from_augmented_distance': 'Theorem 5: concrete covariance-cone and tree-distance geometry — covariance from augmented distance', 'augmented_distance_tendsto': 'Theorem 5: concrete covariance-cone and tree-distance geometry — augmented distance tendsto', 'clade_cone_closed': 'Theorem 5: concrete covariance-cone and tree-distance geometry — clade cone closed', 'finite_clade_family_closed': 'Theorem 5: concrete covariance-cone and tree-distance geometry — finite clade family closed', 'eventual_topology': 'Theorem 5: concrete covariance-cone and tree-distance geometry — eventual topology'}


def block(text):
    return text[text.index(BEGIN):text.index(END)+len(END)]


def signatures(text):
    return {m.group(1): m.group(0).strip() for m in
            re.finditer(r'^theorem (\w+)\b[\s\S]*?(?=\s*:=)', text, re.M)}


def explicit_arguments(header):
    """Names in top-level explicit binders, excluding implicit/instance binders."""
    out, stack, start = [], [], None
    for i, char in enumerate(header):
        if char in '({[':
            if not stack and char == '(':
                start = i + 1
            stack.append(char)
        elif char in ')}]':
            opening = stack.pop()
            if not stack and opening == '(':
                out.extend(header[start:i].split(':', 1)[0].split())
        elif char == ':' and not stack:
            break
    assert all(re.fullmatch(r"[\w₀-₉]+", x) for x in out), out
    return ' '.join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    defs = (ROOT/'GaussianBoundary/Defs.lean').read_text()
    production = '\n'.join(p.read_text() for p in sorted((ROOT/'GaussianBoundary').glob('*.lean')))
    headers = signatures(production)
    common = ('noncomputable section\nopen scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator\n'
              'open MeasureTheory Filter Matrix\n'
              'namespace GaussianBoundaryChallenge\nopen GaussianBoundary\n'
              'variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]\n\n')
    challenge = 'import Mathlib\n\n' + block(defs) + '\n\n' + common
    solution = 'import GaussianBoundary.Main\n\n' + common
    for name in TARGETS:
        header = headers[name]
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + ' := by\n  exact GaussianBoundary.' + name + ' ' + explicit_arguments(header) + '\n\n'
    challenge += 'end GaussianBoundaryChallenge\n'
    solution += 'end GaussianBoundaryChallenge\n'
    palomar = ROOT/'palomar/GaussianBoundary'
    comparator = dict(challenge_module='GaussianBoundary.Challenge', solution_module='GaussianBoundary.Solution',
                      theorem_names=['GaussianBoundaryChallenge.'+x for x in TARGETS], definition_names=[],
                      permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    if not args.check:
        (palomar/'Challenge.lean').write_text(challenge)
        (palomar/'Solution.lean').write_text(solution)
        (palomar/'comparator.json').write_text(json.dumps(comparator, indent=2)+'\n')
        (ROOT/'scripts/Audit.lean').write_text('import GaussianBoundary.Main\n\n' +
            '\n'.join('#print axioms GaussianBoundary.'+x for x in TARGETS)+'\n')
    assert (palomar/'Challenge.lean').read_text() == challenge, 'Challenge differs'
    assert (palomar/'Solution.lean').read_text() == solution, 'Solution differs'
    assert json.loads((palomar/'comparator.json').read_text()) == comparator
    for path in [*(ROOT/'GaussianBoundary').glob('*.lean'), palomar/'Solution.lean']:
        text = re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), path
    assert challenge.count('  sorry\n') == len(TARGETS)
    print(f'PASS: identical definitions; {len(TARGETS)} exact library/Challenge/Solution headers; no implementation holes')


if __name__ == '__main__':
    main()
