"""Generate Challenge, Solution, comparator configuration and axiom checks."""

from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULE = 'LongEdgeParsimony'
SOURCE = ROOT / MODULE
PALOMAR = ROOT / 'palomar' / MODULE
TARGETS = {
    'guarded_scores': ('Guarded', 'T D L hValid'),
    'boundary_identity': ('Forest', 'T U'),
    'private_endpoint_bound': ('Endpoint', 'T E A hPrivate'),
    'padded_scores': ('Padded', 'T D L P step hPrime hOdd hStep hInject hValid'),
    'forced_edges': ('Forced', 'T D L hValid e J hEdge hSplit hUnique A hFit'),
    'component_sum': ('Component', 'T D w parts hParts hNonconstant hDistinct hPositive'),
    'inversion_reachable': ('Walk', 'g h'),
    'adjacent_matching': ('Matching', 'g'),
    'breakpoint_eq': ('Distance', 'g h'),
    'breakpoint_le_inversion': ('Distance', 'g h'),
    'guarded_distances': ('Guarded', 'L t G hG x y'),
    'vertex_count': ('Forest', 'T'),
    'pad_distances': ('PadDistance', 'L P ho d k hd hk G hG x y r hr'),
    'odd_padded_scores': ('Padded', 'T D L P step hOdd hStep hInject hValid'),
    'unique_extension': ('Forced', 'T s A B ha hb ha\' hb\''),
    'eligible_minima': ('Prune', 'T D'),
    'eligible_path': ('Path', 'T D hDistinct w x t hx ht'),
    'weighted_pruning': ('Weighted', 'T D hDistinct w'),
    'saturated_split': ('Forced', 'T D L A hA e J he hJ hCost'),
}


def signature(name, source):
    text = (SOURCE / f'{source}.lean').read_text()
    sig = re.search(rf'^theorem {name}\b([\s\S]*?) := by\n', text, re.MULTILINE)[1]
    if source == 'Forest':
        sig = ' {V : Type*} [DecidableEq V] [Fintype V]\n   ' + sig
    return (sig.replace('(_h', '(h')
            .replace('changes x y', 'Finset.univ.filter fun i => x i ≠ y i')
            .replace('changes (D u) (D v)', 'Finset.univ.filter fun i => D u i ≠ D v i')
            .replace('ends e', '@Quotient.out (V × V) (Sym2.Rel.setoid V) e')
            .replace('coreFit T D L A',
                     '∀ v ∈ Leaves T, ∃ t, (A v).val = CoreWord L (D v) ++ t'))


def generate(role, imported):
    out = f'''module

public import {MODULE}.{imported}

@[expose] public section

namespace {MODULE}Challenge

open {MODULE}

'''
    for name, (source, args) in TARGETS.items():
        out += f'theorem {name}{signature(name, source)} :='
        proof = (' by\n  sorry' if role == 'Challenge'
                 else f'\n  {MODULE}Proof.{name} {args}')
        out += f'{proof}\n\n'
    out += f'end {MODULE}Challenge\n'
    (PALOMAR / f'{role}.lean').write_text(out)


generate('Challenge', 'Defs')
generate('Solution', 'Main')
names = [f'{MODULE}Challenge.{name}' for name in TARGETS]
config = {
    'challenge_module': f'{MODULE}.Challenge',
    'solution_module': f'{MODULE}.Solution',
    'theorem_names': names,
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}
(PALOMAR / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
mods = [f'{MODULE}.{p.stem}' for p in sorted(SOURCE.glob('*.lean'))]
mods.append(f'{MODULE}.Solution')
audit = 'module\npublic meta import Lean.Elab.Command\n'
audit += ''.join('import all '+m+'\n' for m in mods)
audit += '''
open Lean Elab Command

elab "#verify_parsimony" : command => do
  let env ← getEnv
'''
audit += '  let included : List Name := ['+', '.join(chr(96)+m for m in mods)+']\n'
audit += '  let required : List Name := ['+', '.join(chr(96)+m for m in names)+']\n'
audit += '''
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_parsimony
'''
(ROOT / 'scripts/Audit.lean').write_text(audit)
