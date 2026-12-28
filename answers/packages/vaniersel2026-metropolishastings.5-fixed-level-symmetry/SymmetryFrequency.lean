module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace SymmetryFrequency

/-- A tree with a head of arity d labelling each internal vertex. -/
inductive HeadTree (H : ℕ → Type*) where
  | leaf
  | node {d : ℕ} (head : H d) (children : Fin d → HeadTree H)

namespace HeadTree

variable {H : ℕ → Type*}

def score (b : ∀ {d}, H d → ℕ) : HeadTree H → ℕ
  | leaf => 0
  | node head child => b head + ∑ i, score b (child i)

def groupOrder (localOrder : ∀ {d}, H d → ℕ) : HeadTree H → ℕ
  | leaf => 1
  | node head child => localOrder head * ∏ i, groupOrder localOrder (child i)

theorem groupOrder_eq (b : ∀ {d}, H d → ℕ) (localOrder : ∀ {d}, H d → ℕ)
    (size : ∀ {d} (h : H d), localOrder h = 2 ^ b h) (t : HeadTree H) :
    t.groupOrder localOrder = 2 ^ t.score b := by
  induction t with
  | leaf => rfl
  | node head child ih =>
    simp only [groupOrder, score, size, ih, pow_add, Finset.prod_pow_eq_pow_sum]

/-- The type of simultaneous choices of actual port-fixing maps on every head. -/
def Choices (G : ∀ {d}, H d → Type v) : HeadTree H → Type v
  | leaf => PUnit
  | node h c => G h × ((i : _) → Choices G (c i))

theorem choices_card (G : ∀ {d}, H d → Type v) (t : HeadTree H) :
    Nat.card (Choices G t) = t.groupOrder (fun h => Nat.card (G h)) := by
  induction t with
  | leaf => simp [Choices, groupOrder]
  | node h child ih => simp only [Choices, groupOrder, Nat.card_prod, Nat.card_pi, ih]

theorem choices_card_eq_pow (G : ∀ {d}, H d → Type v) (b : ∀ {d}, H d → ℕ)
    (size : ∀ {d} (h : H d), Nat.card (G h) = 2 ^ b h) (t : HeadTree H) :
    Nat.card (Choices G t) = 2 ^ t.score b :=
  (choices_card G t).trans (groupOrder_eq b _ size t)

theorem score_zero_iff (b : ∀ {d}, H d → ℕ) {d} (h : H d) (c : Fin d → HeadTree H) :
    (node h c).score b = 0 ↔ b h = 0 ∧ ∀ i, (c i).score b = 0 := by
  simp [score, Finset.sum_eq_zero_iff]

end HeadTree

/-- The labelled two-exit crossed cherry. The root is 0, the leaves are 5 and 6. -/
def CrossArc (a b : Fin 7) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4)) ∨
  (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 6)

instance (a b : Fin 7) : Decidable (CrossArc a b) := by unfold CrossArc; infer_instance

def CrossAut (f : Equiv.Perm (Fin 7)) : Prop :=
  f 0 = 0 ∧ f 5 = 5 ∧ f 6 = 6 ∧ ∀ a b, CrossArc (f a) (f b) ↔ CrossArc a b

theorem crossed_cherry_automorphisms (f : Equiv.Perm (Fin 7)) :
    CrossAut f ↔ f = 1 ∨ f = Equiv.swap 1 2 := by
  constructor
  · rintro ⟨h0, h5, h6, edge⟩
    have h3 := (edge 3 5).2 (by decide)
    have h4 := (edge 4 6).2 (by decide)
    have h1 := (edge 0 1).2 (by decide)
    have h2 := (edge 0 2).2 (by decide)
    norm_num [CrossArc, h0, h5, h6] at h3 h4 h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (by have he := f.injective (h1.trans h2.symm); norm_num at he)
    · left
      ext i
      fin_cases i <;> simp_all
    · right
      ext i
      fin_cases i <;> norm_num [Equiv.swap_apply_def, h0, h1, h2, h3, h4, h5, h6]
    · exact False.elim (by have he := f.injective (h1.trans h2.symm); norm_num at he)
  · rintro (rfl | rfl)
    · simp [CrossAut]
    · unfold CrossAut
      decide

/-- Height-truncated evaluation of a marked head generating series. -/
def heightValue (z : ℝ) (heads : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => z + heads (heightValue z heads n)

theorem heightValue_le {z t : ℝ} {heads : ℝ → ℝ} (ht : 0 ≤ t)
    (mono : MonotoneOn heads (Set.Icc 0 t)) (h0 : 0 ≤ z + heads 0)
    (cap : z + heads t ≤ t) (n : ℕ) :
    heightValue z heads n ∈ Set.Icc 0 t := by
  induction n with
  | zero => exact ⟨le_rfl, ht⟩
  | succ n ih =>
    exact ⟨le_trans h0 (add_le_add_right (mono ⟨le_rfl, ht⟩ ih ih.1) z),
      le_trans (add_le_add_right (mono ih ⟨ht, le_rfl⟩ ih.2) z) cap⟩

/-- Removing a positive quadratic head moves the admissible evaluation point strictly right. -/
theorem rigid_radius_gap {h hRigid : ℝ → ℝ} {τ ρ β ρRigid : ℝ} (ht : 0 < τ) (hb : 0 < β)
    (rho : ρ = τ - h τ) (removed : hRigid τ + β * τ^2 ≤ h τ)
    (maximal : τ - hRigid τ ≤ ρRigid) : ρ < ρRigid ∧ ρ + β * τ^2 ≤ ρRigid := by
  have gap : 0 < β * τ^2 := by positivity
  constructor <;> linarith

/-- Markov's coefficient bound in the form needed for either exponential tilt. -/
theorem tilted_count {ι : Type*} (items : Finset ι) (weight stat : ι → ℝ)
    (s m : ℝ) (hw : ∀ x ∈ items, 0 ≤ weight x) :
    (∑ x ∈ items with s * m ≤ s * stat x, weight x) * Real.exp (s * m) ≤
      ∑ x ∈ items, weight x * Real.exp (s * stat x) := by
  classical
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ items.filter (fun x => s * m ≤ s * stat x), weight x * Real.exp (s * stat x) :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2) (hw x (Finset.mem_filter.mp hx).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => mul_nonneg (hw x hx) (Real.exp_pos _).le)

end SymmetryFrequency
