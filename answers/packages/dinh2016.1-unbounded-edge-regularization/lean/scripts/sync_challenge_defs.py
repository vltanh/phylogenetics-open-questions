#!/usr/bin/env python3
"""Generate or check the independent statements; never invokes Lean."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS'
END = '-- END SHARED DEFINITIONS'
TARGETS = {
    'edge_count': 'Lemma 1: binary pruning-expression edge count',
    'matrix_unit': 'Lemma 1: stochastic pruning stays in the unit interval',
    'matrix_floor': 'Lemma 1: recursive pendant floor',
    'matrix_bounds': 'Lemma 1: whole-pattern lower and upper bounds',
    'matrix_lipschitz': 'Lemma 1: transition-matrix Lipschitz bound',
    'matrix_loss_bounds': 'Lemma 1: bounded negative log score',
    'matrix_loss_lipschitz': 'Lemma 1: log-score Lipschitz bound',
    'semigroup_pendant_floor': 'Lemma 1: semigroup floor for every length at least e',
    'grid_cover': 'Lemma 2: coordinate grid cover',
    'finite_parameter_net': 'Lemma 2: representatives are actual original parameters',
    'bounded_mean_tail': 'Lemma 2: Hoeffding for independent bounded scores',
    'finite_net_tail': 'Lemma 2: finite-net probability bound',
    'markov_uniform_tail': 'Theorem 3: uniform concentration with no upper edge cap',
    'confidence_calibration': 'Corollary 4: exact exponential-tail calibration',
    'mesh_bias': 'Corollary 4: explicit mesh error',
    'minimizer_exists': 'Proposition 5: existence with compact penalty sublevels',
    'basic_inequality': 'Proposition 5: approximate-minimum comparison',
    'penalty_localization': 'Proposition 5: concentration-based penalty localization',
    'observed_localization': 'Proposition 5: localization from the observed objective',
    'observed_radius': 'Proposition 5: observable bounded-search radius',
    'observed_coordinate_cap': 'Proposition 5: observable cap on every branch coordinate',
    'squared_distance_compact': 'Proposition 5: squared guide distance in a proper space',
    'compact_separation': 'Theorem 6: loss separation on compact sublevels',
    'regularized_consistency': 'Theorem 6: pathwise consistency of approximate minima',
    'ae_uniform_from_tail': 'Theorem 6: summable outer-probability bounds',
    'ae_regularized_consistency': 'Theorem 6: almost-sure consistency',
    'localized_rate': 'Proposition 7: conditional parameter rate',
    'refresh_kernel': 'Proposition 8: literal equal-input transition kernel',
    'site_bounds': 'Proposition 8: equal-input pattern floor',
    'site_lipschitz': 'Proposition 8: equal-input Lipschitz improvement',
    'loss_bounds': 'Proposition 8: equal-input log range',
    'loss_lipschitz': 'Proposition 8: equal-input log Lipschitz bound',
    'uniform_tail': 'Proposition 8: smaller equal-input net',
}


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
    defs = (ROOT/'UnboundedEdges/Defs.lean').read_text()
    production = '\n'.join(p.read_text() for p in sorted((ROOT/'UnboundedEdges').glob('*.lean')))
    headers = signatures(production)
    common = ('noncomputable section\nopen scoped BigOperators Topology\n'
              'open MeasureTheory ProbabilityTheory Filter\n'
              'namespace UnboundedEdgesChallenge\nopen UnboundedEdges\n'
              'variable {S E A : Type*} [Fintype S] [DecidableEq S]\n\n')
    challenge = 'import Mathlib\n\n' + block(defs) + '\n\n' + common
    solution = 'import UnboundedEdges.Main\n\n' + common
    for name in TARGETS:
        header = headers[name]
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + ' := by\n  exact UnboundedEdges.' + name + ' ' + explicit_arguments(header) + '\n\n'
    challenge += 'end UnboundedEdgesChallenge\n'
    solution += 'end UnboundedEdgesChallenge\n'
    palomar = ROOT/'palomar/UnboundedEdges'
    comparator = dict(challenge_module='UnboundedEdges.Challenge', solution_module='UnboundedEdges.Solution',
                      theorem_names=['UnboundedEdgesChallenge.'+x for x in TARGETS], definition_names=[],
                      permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    if not args.check:
        (palomar/'Challenge.lean').write_text(challenge)
        (palomar/'Solution.lean').write_text(solution)
        (palomar/'comparator.json').write_text(json.dumps(comparator, indent=2)+'\n')
        (ROOT/'scripts/Audit.lean').write_text('import UnboundedEdges.Main\n\n' +
            '\n'.join('#print axioms UnboundedEdges.'+x for x in TARGETS)+'\n')
    assert (palomar/'Challenge.lean').read_text() == challenge, 'Challenge differs'
    assert (palomar/'Solution.lean').read_text() == solution, 'Solution differs'
    assert json.loads((palomar/'comparator.json').read_text()) == comparator
    for path in [*(ROOT/'UnboundedEdges').glob('*.lean'), palomar/'Solution.lean']:
        text = re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), path
    assert challenge.count('  sorry\n') == len(TARGETS)
    print(f'PASS: identical definitions; {len(TARGETS)} exact library/Challenge/Solution headers; no implementation holes')


if __name__ == '__main__':
    main()
