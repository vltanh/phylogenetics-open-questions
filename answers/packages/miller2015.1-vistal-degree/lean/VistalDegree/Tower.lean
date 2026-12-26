import VistalDegree.RadicalStep

/-! The explicit nested-radical tower, with no degree-growth hypotheses. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegree

attribute [local instance] Polynomial.algebra

structure RadicalStage where
  K : Type
  L : Type
  [fieldK : Field K]
  [fieldL : Field L]
  [charK : CharZero K]
  [charL : CharZero L]
  [algebra : Algebra K L]
  [finite : FiniteDimensional K L]
  generator : L
  generates : adjoin K {generator} = ⊤
  trace_zero : Algebra.trace K L generator = 0

namespace RadicalStage

attribute [instance] fieldK fieldL charK charL algebra finite

lemma shift_ne_zero (S : RadicalStage) : 1 + S.generator ≠ 0 := by
  intro h
  have hg : S.generator = algebraMap S.K S.L (-1) := by
    simp only [map_neg, map_one]
    linear_combination h
  have ht := S.trace_zero
  rw [hg, Algebra.trace_algebraMap] at ht
  have hn : (Module.finrank S.K S.L : S.K) = 0 := by
    simpa only [nsmul_eq_mul, mul_neg, mul_one, neg_eq_zero] using ht
  exact (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (Module.finrank_pos : 0 < Module.finrank S.K S.L))) hn

def initial : RadicalStage := by
  let A := RatFunc ℂ
  let a : A := RatFunc.X
  letI : Fact (Irreducible (freshPolynomial a)) :=
    ⟨freshPolynomial_irreducible RatFunc.X_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial a)
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc A) N).injective
  letI : FiniteDimensional (RatFunc A) N := (freshPolynomial_monic a).finite_adjoinRoot
  exact
    { K := RatFunc A
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial a)
      generates := IntermediateField.adjoin_root_eq_top _
      trace_zero := fresh_root_trace a }

def advance (S : RadicalStage) : RadicalStage := by
  letI : Fact (Irreducible (freshPolynomial (1 + S.generator))) :=
    ⟨freshPolynomial_irreducible S.shift_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial (1 + S.generator))
  letI : FiniteDimensional (RatFunc S.K) (RatFunc S.L) := ratFunc_finite
  letI : FiniteDimensional (RatFunc S.L) N :=
    (freshPolynomial_monic (1 + S.generator)).finite_adjoinRoot
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc S.L) N).injective
  letI : FiniteDimensional (RatFunc S.K) N :=
    FiniteDimensional.trans (RatFunc S.K) (RatFunc S.L) N
  exact
    { K := RatFunc S.K
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial (1 + S.generator))
      generates := radical_step_generator S.generator S.generates S.trace_zero
      trace_zero := radical_step_trace S.generator }

lemma initial_finrank : Module.finrank initial.K initial.L = 2 :=
  fresh_root_finrank (RatFunc.X : RatFunc ℂ)

lemma advance_finrank (S : RadicalStage) :
    Module.finrank S.advance.K S.advance.L = 2 * Module.finrank S.K S.L := by
  letI : Fact (Irreducible (freshPolynomial (1 + S.generator))) :=
    ⟨freshPolynomial_irreducible S.shift_ne_zero⟩
  exact radical_step_finrank S.generator

end RadicalStage

def radicalTower : ℕ → RadicalStage
  | 0 => RadicalStage.initial
  | n + 1 => (radicalTower n).advance

/-- At depth n there are n+2 independent coordinate variables and exactly 2^(n+1) sheets. -/
theorem radicalTower_finrank (n : ℕ) :
    Module.finrank (radicalTower n).K (radicalTower n).L = 2 ^ (n + 1) := by
  induction n with
  | zero => exact RadicalStage.initial_finrank
  | succ n ih =>
      change Module.finrank (radicalTower n).advance.K (radicalTower n).advance.L = _
      calc
        _ = 2 * 2 ^ (n + 1) := by rw [RadicalStage.advance_finrank, ih]
        _ = 2 ^ (n + 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (n + 1 + 1) := (pow_succ 2 (n + 1)).symm

/-- Exact algebraic degree of the concrete radical describing the genuine wavefront. -/
theorem radicalTower_minimal_degree (n : ℕ) :
    (minpoly (radicalTower n).K (radicalTower n).generator).natDegree = 2 ^ (n + 1) := by
  rw [primitive_natDegree (radicalTower n).generates, radicalTower_finrank]

/-- Every nonzero polynomial equation for the same branch has at least this degree. -/
theorem radicalTower_annihilator_degree (n : ℕ)
    (p : (radicalTower n).K[X]) (hp : p ≠ 0)
    (hroot : aeval (radicalTower n).generator p = 0) :
    2 ^ (n + 1) ≤ p.natDegree := by
  rw [← radicalTower_minimal_degree n]
  exact Polynomial.natDegree_le_of_dvd
    (minpoly.dvd (radicalTower n).K (radicalTower n).generator hroot) hp

end VistalDegree
end
