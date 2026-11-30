#!/usr/bin/env python3
"""Synchronize independent Palomar definitions and same-typed solution statements."""
from pathlib import Path
import json, sys
root = Path(__file__).resolve().parent.parent
statements = [
('pairMass_formula', '(e : Edges) (i : Fin 10)', 'pairMass e i = weight (coordinates e) i / 32', 'e i', 'pairMass_formula'),
('exact_fiber', "(q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')", "coordinateObservation q' = coordinateObservation q ↔\n      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q' = fiber q z", "q q' hq hq'", 'exact_fiber'),
('fiber_admissible_iff', '(q : Coordinates) (hq : Admissible q) (z : ℝ)\n    (hz : 1 < z) (hw : 1 < fiberY q z)', 'Admissible (fiber q z) ↔\n      s q < z ∧ r q < fiberY q z ∧\n      r q*s q+t q < r q*z+s q*fiberY q z ∧\n      s q*t q+fiberY q z-r q < (t q+h q)*z ∧\n      r q*t q+z-s q < (t q-h q)*fiberY q z', 'q hq z hz hw', 'fiber_admissible_iff'),
('positive_dimensional_fiber', '(e : Edges) (he : ValidEdges e)', '∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X (coordinates e)| < ε →\n      ValidEdges (realize (fiber (coordinates e) z)) ∧\n      observation (realize (fiber (coordinates e) z)) = observation e ∧\n      (z ≠ X (coordinates e) → realize (fiber (coordinates e) z) ≠ e)', 'e he', 'positive_dimensional_fiber'),
('generic_exact_fiber', '(q : Edges) (hq : ValidEdges q)\n    (p : GenericEdges) (hp : ValidGenericEdges p)', 'genericObservation p = observation q ↔\n      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates q) z ∧\n        Admissible (fiber (coordinates q) z) ∧\n        p = embed (realize (fiber (coordinates q) z))', 'q hq p hp', 'generic_exact_fiber'),
('single_pairMass_formula', '(p : GenericEdges) (hl : p.a = p.b) (i : Fin 10)', 'genericPairMass p i = Single.weight (Single.coordinates p) i / 32', 'p hl i', 'Single.pairMass_formula'),
('single_recover_X', '(q : Single.Coordinates) (hq : Single.Admissible q)\n    (hd : Single.determinant q ≠ 0)', 'Single.X q = (Single.s q * (Single.k q * Single.r q + Single.delta q * Single.t q) -\n      Single.k q * Single.h q) / (Single.r q * Single.determinant q)', 'q hq hd', 'Single.recover_X'),
('single_generic_exact_fiber', '(p : GenericEdges) (hp : ValidGenericEdges p)\n    (hl : p.a = p.b) (q : GenericEdges) (hq : ValidGenericEdges q)', 'genericObservation q = genericObservation p ↔\n      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY (Single.coordinates p) z ∧\n        Single.Admissible (Single.fiber (Single.coordinates p) z) ∧\n        q = Single.realize (Single.fiber (Single.coordinates p) z)', 'p hp hl q hq', 'Single.generic_exact_fiber'),
('single_positive_dimensional_fiber', '(p : GenericEdges) (hp : ValidGenericEdges p)\n    (hl : p.a = p.b) (hd : Single.determinant (Single.coordinates p) = 0)', '∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - Single.X (Single.coordinates p)| < ε →\n      ValidGenericEdges (Single.realize (Single.fiber (Single.coordinates p) z)) ∧\n      genericObservation (Single.realize (Single.fiber (Single.coordinates p) z)) = genericObservation p ∧\n      (z ≠ Single.X (Single.coordinates p) → Single.realize (Single.fiber (Single.coordinates p) z) ≠ p)', 'p hp hl hd', 'Single.positive_dimensional_fiber'),
('cherry_exception_classification', '(p : GenericEdges) (hp : ValidGenericEdges p)\n    (heq : p.a = p.b ∨ p.d = p.e)', 'Identifiable p ↔\n      (p.a = p.b ∧ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2)) ∨\n      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2))', 'p hp heq', 'Single.cherry_exception_classification'),
('single_fiber_admissible_iff_affine', '(q : Single.Coordinates) (hq : Single.Admissible q)\n    (hd : Single.determinant q = 0) (z : ℝ)', '(Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z) ↔\n      ∀ i : Fin 10, 0 <\n        (![z-1, Single.fiberY q z-1, z-Single.s q,\n          Single.fiberY q z-Single.r q+Single.delta q,\n          Single.fiberY q z-Single.r q-Single.delta q,\n          Single.r q*z+Single.s q*Single.fiberY q z-Single.r q*Single.s q-\n            Single.t q-Single.k q+Single.s q*Single.delta q,\n          (Single.t q+Single.h q+Single.k q+Single.s q*Single.delta q)*z-\n            Single.s q*(Single.t q+Single.k q)-Single.fiberY q z+Single.r q-Single.delta q,\n          (Single.t q+Single.k q-Single.h q)*Single.fiberY q z+\n            (Single.delta q*(Single.r q+Single.delta q)-1)*z+Single.s q-\n            (Single.r q+Single.delta q)*(Single.t q+Single.k q),\n          (1-Single.delta q)*Single.fiberY q z-Single.r q,\n          (1+Single.delta q)*Single.fiberY q z-Single.r q] : Fin 10 → ℝ) i', 'q hq hd z', 'Single.fiber_admissible_iff_affine'),
('single_fiber_domain_interpolation', '(q : Single.Coordinates) (hq : Single.Admissible q)\n    (hd : Single.determinant q = 0) (a b θ : ℝ)\n    (ha : Single.Admissible (Single.fiber q a) ∧ 1 < a ∧ 1 < Single.fiberY q a)\n    (hb : Single.Admissible (Single.fiber q b) ∧ 1 < b ∧ 1 < Single.fiberY q b)\n    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)', 'Single.Admissible (Single.fiber q ((1-θ)*a+θ*b)) ∧\n      1 < (1-θ)*a+θ*b ∧ 1 < Single.fiberY q ((1-θ)*a+θ*b)', 'q hq hd a b θ ha hb hθ hθ1', 'Single.fiber_domain_interpolation'),
]
header='\nnamespace FilteredBinaryChallenge\n\nopen FilteredBinary\n\n'
footer='\nend FilteredBinaryChallenge\n'
def theorem(item, solution):
 name, binders, prop, args, implementation = item
 proof = f'exact FilteredBinary.{implementation} {args}' if solution else 'sorry'
 return f'theorem {name} {binders} :\n    {prop} := by\n  {proof}\n\n'
single_defs = (root/'FilteredBinary/SingleDefs.lean').read_text()
contents = {
 # Preserve the definition-module boundaries: Lean caches numeral proof
 # auxiliaries per module, so concatenating these independent copies changes
 # their elaborated constants even when the copied text is identical.
 'palomar/FilteredBinary/ChallengeDefs.lean': (root/'FilteredBinary/Defs.lean').read_text(),
 'palomar/FilteredBinary/ChallengeSingleDefs.lean': single_defs.replace(
  'public import FilteredBinary.Defs', 'public import FilteredBinary.ChallengeDefs'),
 'palomar/FilteredBinary/Challenge.lean': 'module\n\npublic import FilteredBinary.ChallengeSingleDefs\n\n@[expose] public section\n'+header+''.join(theorem(t,False) for t in statements)+footer,
 'palomar/FilteredBinary/Solution.lean': 'module\n\npublic import FilteredBinary.Main\n\n@[expose] public section\n'+header+''.join(theorem(t,True) for t in statements)+footer,
 'palomar/FilteredBinary/comparator.json': json.dumps({
  'challenge_module':'FilteredBinary.Challenge', 'solution_module':'FilteredBinary.Solution',
  'theorem_names':['FilteredBinaryChallenge.'+t[0] for t in statements],
  'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True},indent=2)+'\n',
}
check='--check' in sys.argv
for name,text in contents.items():
 p=root/name
 if check:
  assert p.read_text()==text, f'{name} differs; rerun scripts/package.py'
 else:
  p.parent.mkdir(parents=True,exist_ok=True); p.write_text(text)
print('Palomar statements and independent definitions match.' if check else 'Palomar package synchronized.')
