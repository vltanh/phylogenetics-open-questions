"""Synchronize independent Palomar files; source checks do not compile Lean."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'BridgeCuts', 'CyclePort', 'Profile', 'GraphInterface',
           'LeafSeparation', 'Structural']
TARGETS = [
    'BridgeCuts.EdgeGraph.reachAfter_contract_iff',
    'BridgeCuts.EdgeGraph.isBond_contract_iff',
    'BridgeCuts.EdgeGraph.isBond_contract_bridges_iff',
    'BridgeCuts.EdgeGraph.leafComponent_contract_eq',
    'BridgeCuts.EdgeGraph.multiplicity_contract_add_selected',
    'BridgeCuts.EdgeGraph.support_preserved_iff_redundant_bridges',
    'BridgeCuts.EdgeGraph.multiplicity_eq_profile',
    'BridgeCuts.EdgeGraph.decode_actual_multiplicity',
    'BridgeCuts.EdgeGraph.recover_contracted_edges',
    'BridgeCuts.EdgeGraph.CyclePort.reach_away_iff',
    'BridgeCuts.EdgeGraph.CyclePort.pair_isBond',
    'BridgeCuts.EdgeGraph.CyclePort.leafComponent_pair_eq',
    'BridgeCuts.EdgeGraph.CyclePort.multiplicity_ge_two',
    'BridgeCuts.EdgeGraph.degree_sum_eq',
    'BridgeCuts.EdgeGraph.exists_label_of_boundary_le_two',
    'BridgeCuts.EdgeGraph.bridge_leafComponent_injective',
    'BridgeCuts.EdgeGraph.recover_contracted_edges_of_sparse',
    'BridgeCuts.EdgeGraph.structural_support_preserved',
    'BridgeCuts.EdgeGraph.structural_decoder',
    'BridgeCuts.EdgeGraph.structural_contraction_injective',
    'BridgeCuts.EdgeGraph.structural_support_and_recovery',
    'profile_injective', 'decode_profile', 'profile_decode',
    'unique_reconstruction', 'realizations_count', 'support_preserved',
    'profile_distance', 'support_preserved_iff',
]


def declarations(source):
    lines = source.splitlines(keepends=True)
    starts = []
    pat = re.compile(r'^(?:@\[[^\n]+\]\s*)?(?:private )?(?:theorem|lemma)\s+')
    i = 0
    while i < len(lines):
        if not pat.match(lines[i]):
            i += 1
            continue
        j = i + 1
        while j < len(lines):
            if lines[j].strip() and not lines[j][0].isspace():
                break
            j += 1
        starts.append((i, j, ''.join(lines[i:j])))
        i = j
    return lines, starts


def make_challenge(solution):
    lines, decls = declarations(solution)
    for i, j, declaration in reversed(decls):
        assert ':= by' in declaration, declaration[:120]
        header = declaration.split(':= by', 1)[0]
        lines[i:j] = [header + ':= by\n  sorry\n\n']
    return ''.join(lines)


def content():
    chunks = ['import Mathlib\n\n']
    for name in MODULES:
        s = (ROOT / 'SplitMultiplicity' / (name + '.lean')).read_text()
        s = re.sub(r'^import .*\n', '', s, flags=re.M)
        chunks.append(s.replace('SplitMultiplicity', 'SplitMultiplicityChallenge'))
    solution = '\n'.join(chunks)
    challenge = make_challenge(solution)
    config = {
        'challenge_module': 'SplitMultiplicity.Challenge',
        'solution_module': 'SplitMultiplicity.Solution',
        'theorem_names': ['SplitMultiplicityChallenge.' + t for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = '''module

public meta import Lean.Elab.Command
import all SplitMultiplicity.Defs
import all SplitMultiplicity.BridgeCuts
import all SplitMultiplicity.CyclePort
import all SplitMultiplicity.Profile
import all SplitMultiplicity.GraphInterface
import all SplitMultiplicity.LeafSeparation
import all SplitMultiplicity.Structural
import all SplitMultiplicity.Solution

open Lean Elab Command

elab "#audit_all" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SplitMultiplicity).isPrefixOf m && m != `SplitMultiplicity.Challenge then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!permitted.contains ·) then
          throwError m!"Nonstandard axioms in {c}: {axioms}"
        checked := checked + 1
  logInfo m!"Audited {checked} library and Solution declarations."

#audit_all
'''
    return {
        'palomar/SplitMultiplicity/Solution.lean': solution,
        'palomar/SplitMultiplicity/Challenge.lean': challenge,
        'palomar/SplitMultiplicity/comparator.json': json.dumps(config, indent=2) + '\n',
        'scripts/Audit.lean': audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    generated = content()
    for path, value in generated.items():
        p = ROOT / path
        if args.check:
            assert p.read_text() == value, 'stale generated file: ' + str(p)
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(value)
    for name in MODULES:
        s = (ROOT / 'SplitMultiplicity' / (name + '.lean')).read_text()
        s = re.sub(r'/\-.*?\-/', '', s, flags=re.S)
        s = re.sub(r'--[^\n]*', '', s)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', s), name
    solution = generated['palomar/SplitMultiplicity/Solution.lean']
    challenge = generated['palomar/SplitMultiplicity/Challenge.lean']
    sd = declarations(solution)[1]
    cd = declarations(challenge)[1]
    assert len(sd) == len(cd)
    assert all(s[2].split(':= by')[0] == c[2].split(':= by')[0] for s, c in zip(sd, cd))
    for t in TARGETS:
        name = t.split('.')[-1]
        assert len(re.findall(r'\btheorem\s+' + re.escape(name) + r'\b', solution)) == 1, name
    print(json.dumps({'matching_targets': len(TARGETS),
                      'matching_declaration_headers': len(sd),
                      'library_admissions': 0,
                      'lean_compilation_run': False}, indent=2))


if __name__ == '__main__':
    main()
