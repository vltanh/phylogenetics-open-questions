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
NS = 'MinSGTGap'
TARGETS = [{'module': 'Anchors', 'name': 'anchors_iff_rootSplit', 'scope': '', 'context': 'variable {A : Type*} [DecidableEq A]\n', 'args': 't old dummy a₀ z₀ hv hfull hdis ha hz', 'source': 'Lemma 1: exact anchor/root-split equivalence'}, {'module': 'Cost', 'name': 'stretch_frontier_cost', 'scope': '', 'context': 'variable {A : Type*} [DecidableEq A]\n', 'args': 'K address t h hroot', 'source': 'Lemma 2: literal LCA stretch identity'}, {'module': 'Dummy', 'name': 'completedTree_side_cost', 'scope': '', 'context': 'variable {A : Type*} [DecidableEq A]\n', 'args': 'n address t h hroot', 'source': 'Lemma 3: full completion cost with constant three'}, {'module': 'Frontier', 'name': 'side_frontier_colorable', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V]\n', 'args': 'H t address hhead ht hg hfull b', 'source': 'Lemma 4: actual proper frontier coloring'}, {'module': 'Witness', 'name': 'exists_color_witness', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V]\n', 'args': 'H address hhead k color hcolor', 'source': 'Lemma 5: concrete color-class tree construction'}, {'module': 'Feasibility', 'name': 'feasible_normalization', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ address u hu', 'source': 'Theorem 6: arbitrary feasible candidate normalization'}, {'module': 'Main', 'name': 'candidate_extraction', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ address hhead u hu', 'source': 'Theorem 7: extracted coloring and cost lower bound'}, {'module': 'Main', 'name': 'chromatic_lower_bound', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ address hhead χ hχ u hu', 'source': 'Theorem 7: chromatic lower-bound consequence'}, {'module': 'Main', 'name': 'coloring_upper_witness', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ address hhead h hdepth k hk', 'source': 'Theorem 8: actual feasible upper witness'}, {'module': 'Main', 'name': 'approximation_transfer', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ address hhead h hdepth hamp χ hχ α hα u hu happrox', 'source': 'Theorem 9: factor-three-halves approximation transfer'}, {'module': 'Main', 'name': 'feasible_gene_count', 'scope': '', 'context': 'variable {V : Type*} [DecidableEq V] [Fintype V]\n', 'args': 'H n v₀ u hu', 'source': 'Supporting identity: exact number of sampled genes'}]


def signature(t):
    src = (ROOT / 'lean' / NS / (t['module'] + '.lean')).read_text()
    match = re.search(r'^theorem\s+' + re.escape(t['name']) + r'\b[\s\S]*?:= by', src, re.M)
    assert match, t['name']
    header = match.group(0).removesuffix(':= by').rstrip()
    return re.sub(r'\bTree\b', f'{NS}.Tree', header)


def target_file(solution):
    imports = f'import {NS}.Main\n' if solution else f'import {NS}.Defs\n'
    out = [imports, f'namespace {NS}Challenge\nopen {NS}\n']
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
             status="proved") for t in TARGETS]}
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
