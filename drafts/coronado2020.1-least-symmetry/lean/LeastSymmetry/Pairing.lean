import Mathlib

/-!
Unordered root pairs and the extra automorphism at equal children. `Sym2`
identifies the two child orders. No ordered-tree inequality is used as a
substitute for nonisomorphism.
-/
namespace LeastSymmetry

variable {α : Type*} [DecidableEq α]

/-- The symmetry-vertex count at a root with two unordered child shapes. -/
def pairScore (f : α → ℕ) : Sym2 α → ℕ :=
  Sym2.lift ⟨fun a b => f a + f b + if a = b then 1 else 0,
    by intro a b; by_cases h : a = b <;> simp [h, eq_comm, Nat.add_comm]⟩

@[simp] theorem pairScore_mk (f : α → ℕ) (a b : α) :
    pairScore f s(a,b) = f a + f b + if a = b then 1 else 0 := rfl

def TwoMinima (f : α → ℕ) (m : ℕ) : Prop :=
  ∃ a b, a ≠ b ∧ f a = m ∧ f b = m

noncomputable instance twoMinimaDecidable (f : α → ℕ) (m : ℕ) :
    Decidable (TwoMinima f m) := Classical.propDecidable _

/-- Equal-size root optimum; one minimum child shape is insufficient to
remove the extra root symmetry. -/
theorem pair_lower (f : α → ℕ) (m : ℕ) (hlow : ∀ a, m ≤ f a)
    (q : Sym2 α) :
    2*m + (if TwoMinima f m then 0 else 1) ≤ pairScore f q := by
  classical
  induction q using Sym2.ind with | _ a b =>
    have ha := hlow a
    have hb := hlow b
    by_cases ht : TwoMinima f m
    · simp only [ht, if_true, add_zero, pairScore_mk]
      split_ifs <;> omega
    · simp only [ht, if_false, pairScore_mk]
      by_cases hab : a = b
      · simp only [hab, if_true]; omega
      · rw [if_neg hab]
        have hn : ¬ (f a = m ∧ f b = m) := by
          rintro ⟨ea,eb⟩
          exact ht ⟨a,b,hab,ea,eb⟩
        omega

/-- The lower bound is attained, including the unique-minimum case. -/
theorem pair_attained (f : α → ℕ) (m : ℕ) (hm : ∃ a, f a = m) :
    ∃ q : Sym2 α,
      pairScore f q = 2*m + (if TwoMinima f m then 0 else 1) := by
  classical
  by_cases ht : TwoMinima f m
  · obtain ⟨a,b,hab,ha,hb⟩ := ht
    refine ⟨s(a,b), ?_⟩
    simp [pairScore_mk,hab,ha,hb,ht]; omega
  · obtain ⟨a,ha⟩ := hm
    refine ⟨s(a,a), ?_⟩
    simp [pairScore_mk,ha,ht]; omega

/-- When two minimum shapes exist, exactly the distinct minimum pairs attain
root score 2m. -/
theorem pair_at_double_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m ↔ f a = m ∧ f b = m ∧ a ≠ b := by
  have ha := hlow a
  have hb := hlow b
  by_cases h : a = b
  · subst b
    simp only [pairScore_mk,if_pos rfl,ne_eq,not_true_eq_false,and_false,iff_false]
    omega
  · simp only [pairScore_mk,if_neg h,add_zero,h,and_true]
    omega

/-- The other equality case includes a minimum shape paired with one whose
score is exactly one larger; omitting it loses true optimizers. -/
theorem pair_at_successor_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m+1 ↔
      (a=b ∧ f a=m) ∨
      (a≠b ∧ ((f a=m ∧ f b=m+1) ∨ (f b=m ∧ f a=m+1))) := by
  have ha := hlow a
  have hb := hlow b
  by_cases h : a = b
  · subst b
    simp only [pairScore_mk,if_pos rfl,true_and,ne_eq,not_true_eq_false,
      false_and,or_false]
    omega
  · simp only [pairScore_mk,if_neg h,add_zero,h,false_and,true_and,false_or]
    omega

/-- Distinct minimum child shapes remain distinct after unordered pairing. -/
theorem three_pairs_distinct (a b c : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    s(a,b) ≠ s(a,c) ∧ s(a,b) ≠ s(b,c) ∧ s(a,c) ≠ s(b,c) := by
  simp only [ne_eq,Sym2.eq_iff]
  aesop

/-- Exact equality classification for an unordered square with precisely
three minimum objects. This is the induction step of the dyadic-ray theorem. -/
theorem three_pairs_exhaust (f : α → ℕ) (m : ℕ)
    (a b c : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hlow : ∀ x, m≤f x)
    (hexact : ∀ x, f x=m ↔ x=a ∨ x=b ∨ x=c) (q : Sym2 α) :
    pairScore f q = 2*m ↔ q=s(a,b) ∨ q=s(a,c) ∨ q=s(b,c) := by
  induction q using Sym2.ind with | _ x y =>
    rw [pair_at_double_iff f m hlow x y,hexact x,hexact y]
    simp only [Sym2.eq_iff]
    aesop

/-- Three no-worse retained child shapes yield three no-worse distinct
unordered parent shapes when both original children were discarded. -/
theorem three_pairs_below (f : α → ℕ) (a b c x y : α)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : f a≤f x) (hb : f b≤f x) (hc : f c≤f x)
    (hxy : f x≤f y) :
    pairScore f s(a,b) ≤ pairScore f s(x,y) ∧
    pairScore f s(a,c) ≤ pairScore f s(x,y) ∧
    pairScore f s(b,c) ≤ pairScore f s(x,y) := by
  simp only [pairScore_mk,if_neg hab,if_neg hac,if_neg hbc,add_zero]
  split_ifs <;> omega

end LeastSymmetry
