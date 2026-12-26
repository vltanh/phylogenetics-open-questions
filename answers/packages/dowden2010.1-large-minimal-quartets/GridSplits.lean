import Std
import Std.Tactic

/-! The mixed-split classification in the composition theorem. A side is a two-coloring
of the taxa. A tree's edge splits are mutually compatible: no edge can split both pairs
separated from one another by another edge. The model also admits polytomies. -/
namespace LargeMinimalQuartets.Grid

variable {X : Type}
abbrev Side (X : Type) := X → Bool
abbrev Splits (X : Type) := Side X → Prop

def Separates (s : Side X) (a b c d : X) : Prop :=
  s a = s b ∧ s c = s d ∧ s a ≠ s c

def Displays (T : Splits X) (a b c d : X) : Prop := ∃ s, T s ∧ Separates s a b c d

def Compatible (T : Splits X) : Prop :=
  ∀ s, T s → ∀ t, T t → ∀ a b c d,
    Separates s a b c d → t a ≠ t b → t c ≠ t d → False

def Observations (T : Splits X) (A B : Nat → X) (p q : Nat) : Prop :=
  (∀ i < p, ∀ j < q, (i+1 ≠ p ∨ j ≠ 0) →
    Displays T (A i) (A (i+1)) (B j) (B (j+1))) ∧
  Displays T (A 0) (B 0) (A p) (B q)

def Changes (s : Side X) (A : Nat → X) (p : Nat) : Prop :=
  ∃ i < p, s (A i) ≠ s (A (i+1))

def Central (s : Side X) (A B : Nat → X) (p q : Nat) : Prop :=
  (∀ i < p, s (A i) = s (A 0)) ∧ (∀ j, 0 < j → j ≤ q → s (B j) = s (B q)) ∧
  Separates s (A 0) (B 0) (A p) (B q)

private theorem const_of_no_step {f : Nat → Bool} {lo hi : Nat} (h : lo ≤ hi)
    (hs : ∀ i, lo ≤ i → i < hi → f i = f (i+1)) : f lo = f hi := by
  induction hi with
  | zero =>
    have e : lo = 0 := by omega
    rw [e]
  | succ hi ih =>
    by_cases e : lo = hi+1
    · simp [e]
    · exact (ih (by omega) (fun i il iu => hs i il (by omega))).trans (hs hi (by omega) (by omega))

private theorem has_change {s : Side X} {A : Nat → X} {p : Nat} (h : s (A 0) ≠ s (A p)) :
    Changes s A p := by
  by_cases hc : Changes s A p
  · exact hc
  · apply False.elim
    apply h
    apply const_of_no_step (f := fun k => s (A k)) (Nat.zero_le p)
    intro i _ hi
    exact Classical.byContradiction (fun hn => hc ⟨i,hi,hn⟩)

theorem transition_cell {T : Splits X} {A B : Nat → X} {p q : Nat}
    (hT : Compatible T) (ho : Observations T A B p q) {s : Side X} (hs : T s)
    {i j : Nat} (hi : i < p) (hj : j < q)
    (ha : s (A i) ≠ s (A (i+1))) (hb : s (B j) ≠ s (B (j+1))) : i+1 = p ∧ j = 0 := by
  have h : ¬ (i+1 ≠ p ∨ j ≠ 0) := by
    intro other
    obtain ⟨t,ht,hq⟩ := ho.1 i hi j hj other
    exact hT t ht s hs _ _ _ _ hq ha hb
  omega

/-- Every edge separating labels in both blocks is the same unordered central split. -/
theorem mixed_is_central {T : Splits X} {A B : Nat → X} {p q : Nat}
    (hT : Compatible T) (ho : Observations T A B p q) {s : Side X} (hs : T s)
    (ha : Changes s A p) (hb : Changes s B q) : Central s A B p q := by
  obtain ⟨i,hi,hai⟩ := ha
  obtain ⟨j,hj,hbj⟩ := hb
  obtain ⟨hip,rfl⟩ := transition_cell hT ho hs hi hj hai hbj
  subst p
  have left : ∀ k < i+1, s (A k) = s (A 0) := by
    intro k hk
    symm
    apply const_of_no_step (f := fun k => s (A k)) (Nat.zero_le k)
    intro t _ ht
    apply Classical.byContradiction
    intro h
    have he := (transition_cell hT ho hs (by omega : t < i+1) hj h hbj).1
    omega
  have right : ∀ k, 0 < k → k ≤ q → s (B k) = s (B q) := by
    intro k hk hkq
    apply const_of_no_step (f := fun k => s (B k)) hkq
    intro t hkt ht
    apply Classical.byContradiction
    intro h
    have he := (transition_cell hT ho hs hi ht hai h).2
    omega
  have a : s (A 0) ≠ s (A (i+1)) := (left i (by omega)) ▸ hai
  have b : s (B 0) ≠ s (B q) := by rwa [← right 1 (by omega) (by omega)]
  obtain ⟨t,ht,he⟩ := ho.2
  have orientation : ¬ (s (A 0) ≠ s (B 0) ∧ s (A (i+1)) ≠ s (B q)) :=
    fun z => hT t ht s hs _ _ _ _ he z.1 z.2
  refine ⟨left, right, ?_⟩
  cases h₀ : s (A 0) <;> cases h₁ : s (A (i+1)) <;>
    cases h₂ : s (B 0) <;> cases h₃ : s (B q) <;>
    simp_all [Separates]

/-- Existence follows from the edge witnessing the endpoint quartet. -/
theorem exists_central {T : Splits X} {A B : Nat → X} {p q : Nat}
    (hT : Compatible T) (ho : Observations T A B p q) : ∃ s, T s ∧ Central s A B p q := by
  obtain ⟨s,hs,he⟩ := ho.2
  apply Exists.intro s
  refine ⟨hs,mixed_is_central hT ho hs (has_change he.2.2) (has_change ?_)⟩
  simpa [← he.1, ← he.2.1] using he.2.2

/-- A pure A-side can contain the terminal a_p only if it contains no other A-label.
The symmetric assertion for pure B-sides is included. -/
theorem pure_sides {T : Splits X} {A B : Nat → X} {p q : Nat}
    (hT : Compatible T) (ho : Observations T A B p q) {s : Side X} (hs : T s) :
    ((∀ j, j ≤ q → s (B j) = s (B 0)) → s (A p) ≠ s (B 0) →
      ∀ i < p, s (A i) = s (B 0)) ∧
    ((∀ i, i ≤ p → s (A i) = s (A 0)) → s (B 0) ≠ s (A 0) →
      ∀ j, 0 < j → j ≤ q → s (B j) = s (A 0)) := by
  obtain ⟨t,ht,left,right,he⟩ := exists_central hT ho
  constructor
  · intro hb ha i hi
    apply Classical.byContradiction
    intro h
    have hz : Separates t (A i) (B 0) (A p) (B q) := ⟨(left i hi).trans he.1,he.2.1,
      (left i hi) ▸ he.2.2⟩
    exact hT t ht s hs _ _ _ _ hz h (by simpa [hb q (Nat.le_refl q)] using ha)
  · intro ha hb j hj hjq
    apply Classical.byContradiction
    intro h
    have hz : Separates t (B 0) (A 0) (B j) (A p) := ⟨he.1.symm,(right j hj hjq).trans he.2.1.symm,
      by simpa [← he.1, right j hj hjq, ← he.2.1] using he.2.2⟩
    exact hT t ht s hs _ _ _ _ hz hb (by simpa [ha p (Nat.le_refl p)] using h)

end LargeMinimalQuartets.Grid
