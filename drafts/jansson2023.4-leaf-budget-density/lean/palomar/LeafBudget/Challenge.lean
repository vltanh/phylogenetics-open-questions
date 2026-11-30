import Mathlib

namespace LeafBudgetChallenge

structure Triplet where
  left : ℕ
  right : ℕ
  out : ℕ
  deriving DecidableEq

def Proper (t : Triplet) : Prop :=
  t.left ≠ t.right ∧ t.left ≠ t.out ∧ t.right ≠ t.out

def support (t : Triplet) : Finset ℕ := {t.left, t.right, t.out}

def Laminar (H : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def TreeOn (S : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  S.Nonempty ∧ S ∈ H ∧
  (∀ x ∈ S, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ S) ∧ Laminar H

def Displays (S : Finset ℕ) (H : Finset (Finset ℕ)) (t : Triplet) : Prop :=
  support t ⊆ S ∧ ∃ C ∈ H, t.left ∈ C ∧ t.right ∈ C ∧ t.out ∉ C

def restrict (H : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (H.image (fun C => C ∩ S)).filter Finset.Nonempty

def complete (S : Finset ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  insert S (F ∪ S.image (fun x => {x}))

def suffixes (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.image (fun j => S.filter (fun x => j ≤ x))

def caterpillar (S : Finset ℕ) : Finset (Finset ℕ) := complete S (suffixes S)

noncomputable def score {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) (H : Finset (Finset ℕ)) : ℚ := by
  classical
  exact ∑ i ∈ I, if Displays S H (t i) then w i else 0

noncomputable def mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if support (t i) ⊆ S then w i else 0

noncomputable def hyperMass {ι : Type*} (I : Finset ι) (e : ι → Finset ℕ)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if e i ⊆ S then w i else 0

def Compatible {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (U : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  TreeOn U H ∧ ∀ i ∈ I, Proper (t i) ∧ Displays U H (t i)

def BudgetFeasible (U : Finset ℕ) (k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ U ∧ S.card = k ∧ S.Nonempty

def PairTriplet (p : ℕ × ℕ) : Triplet := ⟨p.1 + 1, p.2 + 1, 0⟩

def lift (V : Finset ℕ) : Finset ℕ := insert 0 (V.image Nat.succ)

def unlift (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred

noncomputable def edgeMass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : ℚ := by
  classical
  exact ∑ p ∈ E, if p.1 ∈ V ∧ p.2 ∈ V then w p else 0

theorem restriction_tree {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hH : TreeOn U H) (hS : S.Nonempty) (hSU : S ⊆ U) :
    TreeOn S (restrict H S) := by
  sorry

theorem restriction_display {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hSU : S ⊆ U) (t : Triplet) :
    Displays S (restrict H S) t ↔ support t ⊆ S ∧ Displays U H t := by
  sorry

theorem caterpillar_tree {S : Finset ℕ} (hS : S.Nonempty) :
    TreeOn S (caterpillar S) := by
  sorry

theorem score_le_mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : Finset ℕ) (H : Finset (Finset ℕ)) :
    score I t w S H ≤ mass I t w S := by
  sorry

theorem compatible_restriction_score {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) {U S : Finset ℕ}
    {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H) (hSU : S ⊆ U) :
    score I t w S (restrict H S) = mass I t w S := by
  sorry

theorem compatible_budget_threshold {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U : Finset ℕ} {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H)
    (k : ℕ) (b : ℚ) :
    (∃ S K, BudgetFeasible U k S ∧ TreeOn S K ∧ b ≤ score I t w S K) ↔
    ∃ S, BudgetFeasible U k S ∧ b ≤ mass I t w S := by
  sorry

theorem compatible_optimizer {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (k : ℕ) (hS : BudgetFeasible U k S)
    (hmax : ∀ A, BudgetFeasible U k A → mass I t w A ≤ mass I t w S) :
    TreeOn S (restrict H S) ∧
    ∀ A K, BudgetFeasible U k A → TreeOn A K →
      score I t w A K ≤ score I t w S (restrict H S) := by
  sorry

theorem hypergraph_realization {ι : Type*} (I : Finset ι)
    (a b c : ι → ℕ) (U : Finset ℕ) (hU : U.Nonempty)
    (hlabels : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U ∧ c i ∈ U)
    (horder : ∀ i ∈ I, a i < b i ∧ b i < c i) :
    Compatible I (fun i => ⟨b i, c i, a i⟩) U (caterpillar U) := by
  sorry

theorem oriented_support (a b c : ℕ) :
    support (⟨b, c, a⟩ : Triplet) = ({a, b, c} : Finset ℕ) := by
  sorry

theorem orientation_mass {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    (w : ι → ℚ) (S : Finset ℕ) :
    mass I (fun i => ⟨b i, c i, a i⟩) w S =
      hyperMass I (fun i => {a i, b i, c i}) w S := by
  sorry

theorem outgroup_tree {U : Finset ℕ} (hU : U.Nonempty) :
    TreeOn (lift U) (complete (lift U) {U.image Nat.succ}) := by
  sorry

theorem outgroup_compatible (E : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (hU : U.Nonempty) (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) :
    Compatible E PairTriplet (lift U) (complete (lift U) {U.image Nat.succ}) := by
  sorry

theorem outgroup_mass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : mass E PairTriplet w (lift V) = edgeMass E w V := by
  sorry

theorem absent_outgroup_zero (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (S : Finset ℕ) (hzero : 0 ∉ S) : mass E PairTriplet w S = 0 := by
  sorry

theorem lift_unlift {S : Finset ℕ} (hzero : 0 ∈ S) : lift (unlift S) = S := by
  sorry

theorem unlift_card {S : Finset ℕ} (hzero : 0 ∈ S) :
    (unlift S).card + 1 = S.card := by
  sorry

theorem outgroup_positive_threshold (E : Finset (ℕ × ℕ))
    (w : (ℕ × ℕ) → ℚ) (hw : ∀ p ∈ E, 0 ≤ w p)
    (U : Finset ℕ) (hU : U.Nonempty)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2)
    (k : ℕ) (b : ℚ) (hb : 0 < b) :
    (∃ S H, BudgetFeasible (lift U) (k + 1) S ∧ TreeOn S H ∧
      b ≤ score E PairTriplet w S H) ↔
    ∃ V, V ⊆ U ∧ V.card = k ∧ b ≤ edgeMass E w V := by
  sorry

end LeafBudgetChallenge
