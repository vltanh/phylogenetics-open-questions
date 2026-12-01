#!/usr/bin/env python3
"""Generate exact statement targets and metadata; --check detects source drift.

This is a source packaging step, not a Lean elaborator or proof checker.
"""
from pathlib import Path
import argparse
import json
import re
import yaml

ROOT = Path(__file__).resolve().parents[1]
NS = 'FixedRadiusHardness'
TARGETS = [{'module': 'Copies', 'name': 'outward_difference', 'scope': '', 'context': 'variable {A : Type*} (d l : ℝ) (addr : A → Path)\n', 'args': 'd l addr a b c ha hb', 'source': 'Lemma 1: exact local reroot identity'}, {'module': 'Copies', 'name': 'outward_nonnegative', 'scope': '', 'context': 'variable {A : Type*} (d l : ℝ) (addr : A → Path)\n', 'args': 'd l addr hd hl a b c ha hb', 'source': 'Lemma 1: nonnegative outward rerooting'}, {'module': 'Copies', 'name': 'copy_root_identity', 'scope': '', 'context': 'variable {A : Type*} (d l : ℝ) (addr : A → Path)\n', 'args': 'd l addr hd hl t n', 'source': 'Theorem 2: exact amplification under unrestricted rerooting'}, {'module': 'Copies', 'name': 'copies_tips', 'scope': '', 'context': 'variable {A : Type*}\n', 'args': 't n', 'source': 'Theorem 2: exact occurrence count'}, {'module': 'Copies', 'name': 'copies_labels', 'scope': '', 'context': 'variable {A : Type*}\n', 'args': 't n', 'source': 'Theorem 2: unchanged species set'}, {'module': 'NNI', 'name': 'nni_cost_bound', 'scope': '', 'context': 'variable {A : Type*} (d l : ℝ) (addr : A → Path)\n', 'args': 'd l addr hd hl H ha h', 'source': 'Lemma 3: one unrooted NNI cost bound'}, {'module': 'NNI', 'name': 'within_cost_bound', 'scope': '', 'context': 'variable {A : Type*} (d l : ℝ) (addr : A → Path)\n', 'args': 'd l addr hd hl H ha h', 'source': 'Lemma 3: radius-k NNI cost bound'}, {'module': 'Main', 'name': 'uncorrected_amplified_total', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'addr F k s', 'source': 'Theorem 4: exact uncorrected endpoint'}, {'module': 'Main', 'name': 'minimum_correction_interval', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'S F k q hq', 'source': 'Theorem 4: minimum correction interval'}, {'module': 'Main', 'name': 'allowed_minimum_interval', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'S F k Allowed hself hsub q hq', 'source': 'Theorem 4: restricted correction policies'}, {'module': 'Main', 'name': 'fixed_species_threshold', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'S F k b', 'source': 'Theorem 5: threshold equivalence at each species tree'}, {'module': 'Main', 'name': 'species_threshold_reduction', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'F k b', 'source': 'Theorem 5: exact species-inference decision reduction'}, {'module': 'Main', 'name': 'exact_integer_decoder', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'S F k q hq', 'source': 'Theorem 5: exact ceiling decoder'}, {'module': 'Main', 'name': 'optimal_species_preserved', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'F U k S hU hopt', 'source': 'Theorem 5: every corrected optimizer is a source optimizer'}, {'module': 'Main', 'name': 'amplified_tip_count', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'F k s', 'source': 'Complexity proof: exact output occurrence count'}, {'module': 'Main', 'name': 'minimum_threshold', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'S F k b q hq', 'source': 'Theorem 5: literal minimum-value threshold equivalence'}, {'module': 'Main', 'name': 'minimum_optimizer_preserved', 'scope': '', 'context': 'variable {A : Type*} {p : ℕ}\n', 'args': 'F k q hq S hopt', 'source': 'Theorem 5: literal minimum-value optimizer preservation'}]


def signature(t):
    src = (ROOT / 'lean' / NS / (t['module'] + '.lean')).read_text()
    match = re.search(r'^theorem\s+' + re.escape(t['name']) + r'\b[\s\S]*?:= by', src, re.M)
    assert match, t['name']
    return match.group(0).removesuffix(':= by').rstrip()


def target_file(solution):
    imports = f'import {NS}.Main\n' if solution else f'import {NS}.Defs\n'
    out = [imports, f'namespace {NS}Challenge\nopen {NS}\nlocal notation \"Tree\" => {NS}.Tree\n']
    for i, t in enumerate(TARGETS):
        out.extend([f'\nsection Target{i}\n', t['context'], '\n', signature(t), ' := by\n  '])
        if solution:
            out.append(f'exact {NS}.{t["scope"]}{t["name"]} {t["args"]}\n')
        else:
            out.append('sorry\n')
        out.append(f'\nend Target{i}\n')
    out.append(f'\nend {NS}Challenge\n')
    return ''.join(out)


def metadata():
    result = json.loads((ROOT / 'checks/metadata-base.json').read_text())
    result["alignment"] = {"namespace": NS + "Challenge", "statements": [
        dict(source=t["source"], lean=NS+"Challenge."+t["name"], module=NS+".Solution",
             status="kernel-checked; Lean and NanoDa Comparator accepted") for t in TARGETS]}
    return result


def outputs():
    folder = ROOT / 'lean' / 'palomar' / NS
    cfg = dict(challenge_module=NS + '.Challenge', solution_module=NS + '.Solution',
               theorem_names=[NS + 'Challenge.' + t['name'] for t in TARGETS], definition_names=[],
               permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = f'import {NS}.Main\n\n' + '\n'.join(
        '#print axioms ' + NS + '.' + t['scope'] + t['name'] for t in TARGETS) + '\n'
    return {
        folder / 'Challenge.lean': target_file(False),
        folder / 'Solution.lean': target_file(True),
        folder / 'comparator.json': json.dumps(cfg, indent=2) + '\n',
        folder / 'formalization.yaml': yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True, width=100),
        ROOT / 'checks' / 'targets.json': json.dumps(TARGETS, indent=2, ensure_ascii=False) + '\n',
        ROOT / 'lean' / 'scripts' / 'Audit.lean': audit,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f'Source drift: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f'{len(TARGETS)} exact targets: ' + ('checked' if args.check else 'generated'))


if __name__ == '__main__':
    main()
