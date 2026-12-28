module

public import CoupledQuartets.FirstHit
public import CoupledQuartets.Model
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace CoupledQuartets


open MvPolynomial

abbrev PolynomialCF (v : ℕ) := MvPolynomial (Parameter v) ℚ

variable {v : ℕ}

def massPoly (b : Bool) (s : QuartetState v) (a : Label → Slot) : PolynomialCF v :=
  if b then
    ∑ j, if a = sameSlot s j then X (.inr (latest s,j)) else 0
  else
    ∏ i, if s i = latest s then X (.inr (latest s,a i)) else if a i = 0 then 1 else 0

def keepPoly (s : QuartetState v) (a : Label → Slot) (j : Slot) : PolynomialCF v :=
  X (.inl (latest s,j)) ^ pairCount s a j

def hitPoly (s : QuartetState v) (a : Label → Slot) (j : Slot)
    (i : Resolution) : PolynomialCF v :=
  if pairCount s a j = 0 then 0 else
  (1 - keepPoly s a j) * C ((pairCount s a j : ℚ)⁻¹) * ((matching (active s a j) i).card : PolynomialCF v)

def answerPoly (shape : Network v) (b : Bool) :
    ℕ → QuartetState v → Resolution → PolynomialCF v
  | 0, _, _ => C (1/3)
  | k + 1, s, i =>
    if (latest s).val = 0 then C (1/3) else
      ∑ a : Label → Slot, massPoly b s a *
        (hitPoly s a 0 i + keepPoly s a 0 * hitPoly s a 1 i +
          keepPoly s a 0 * keepPoly s a 1 * answerPoly shape b k (advance shape s a) i)

def interpret (N : Network v) : PolynomialCF v →+* ℝ :=
  eval₂Hom (algebraMap ℚ ℝ) (parameters N)

lemma interpret_X (N : Network v) (x : Parameter v) :
    interpret N (X x) = parameters N x := eval₂_X _ _ _

lemma interpret_C (N : Network v) (r : ℚ) :
    interpret N (C r) = (r : ℝ) := eval₂Hom_C _ _ _

lemma interpret_mass (N : Network v) (b : Bool) (s : QuartetState v) (a : Label → Slot) :
    interpret N (massPoly b s a) = allocationMass N b s a := by
  cases b
  · rw [independent_mass]
    simp [massPoly,localWeight,map_prod,apply_ite (interpret N),interpret_X,parameters]
  · rw [common_alloc]
    simp [massPoly,map_sum,apply_ite (interpret N),interpret_X,parameters]

lemma interpret_keep (N : Network v) (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    interpret N (keepPoly s a j) = keep N s a j := by
  rw [keepPoly,map_pow,interpret_X]
  rfl

lemma interpret_hit (N : Network v) (s : QuartetState v) (a : Label → Slot) (j : Slot)
    (i : Resolution) : interpret N (hitPoly s a j i) = hit N s a j i := by
  unfold hitPoly hit
  split
  · exact map_zero (interpret N)
  · rw [map_mul,map_mul,map_sub,map_one,interpret_C,interpret_keep,map_natCast,
      Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv]
    rfl

lemma answer_eval (shape N : Network v) (e : N.parent = shape.parent) (b : Bool)
    (k : ℕ) (s : QuartetState v) (i : Resolution) :
    interpret N (answerPoly shape b k s i) = value N b k s i := by
  induction k generalizing s with
  | zero => simp [answerPoly,value,interpret_C]
  | succ k ih =>
    have step (a : Label → Slot) : advance N s a = advance shape s a := by
      funext l
      simp [advance,e]
    by_cases h : (latest s).val = 0
    · simp [answerPoly,value,interpret_C,h]
    · simp only [answerPoly,value,ite_eq_right h,map_sum,map_mul,map_add,interpret_mass,
        interpret_hit,interpret_keep,step,ih]

theorem cf_polynomial {v : ℕ} (shape : Network v) (common : Bool)
    (s : QuartetState v) (i : Resolution) :
    ∃ P : MvPolynomial (Parameter v) ℚ,
      ∀ N : Network v, N.parent = shape.parent →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (parameters N) P = cf N common s i :=
  ⟨answerPoly shape common (4*v) s i,fun N e => answer_eval shape N e common _ s i⟩

lemma coupled_continuous {q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) : Continuous (coupled shape common rows) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  obtain ⟨P,hP⟩ := cf_polynomial shape common (rows k) i
  convert MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) P) using 1
  ext x
  rw [eval_map]
  have h : parameters (realize shape x) = x := by
    funext t
    cases t <;> rfl
  rw [← h,hP (realize shape x) rfl,h]
  rfl

theorem coupled_compact {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (D : Set (Parameter v → ℝ))
    (hc : IsCompact D) (hne : D.Nonempty) (hv : ∀ x ∈ D, valid (realize shape x)) :
    let I := coupled shape common rows '' D
    IsCompact I ∧ I.Nonempty ∧ ∀ p ∈ I, isCF p := by
  refine ⟨hc.image (coupled_continuous shape common rows),hne.image _,?_⟩
  rintro p ⟨x,hx,rfl⟩
  exact ⟨fun k => (cf_distribution _ (hv x hx) common (rows k)).1,
         fun k => (cf_distribution _ (hv x hx) common (rows k)).2⟩

end CoupledQuartets
