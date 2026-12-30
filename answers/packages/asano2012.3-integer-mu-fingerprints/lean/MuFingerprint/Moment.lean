module

public import MuFingerprint.StripDefs

@[expose] public section

namespace MuFingerprint

private def defect (m z : ℤ) := (z - m) * (z - m - 1)

private lemma nat_gap (m z : ℤ) : 0 ≤ defect m z := by
  rcases le_or_gt z m with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma gap_zero (m z : ℤ) : defect m z = 0 ↔ z = m ∨ z = m + 1 := by
  simp only [defect,mul_eq_zero]
  omega

private def cutoff (a b i : ℤ) := (2*i - 2*a + 1) * (2*i - 2*(max (a-1) b) - 1)

private lemma signs (a b i : ℤ) :
    (a ≤ i ∧ i ≤ b → cutoff a b i < 0) ∧
    (¬ (a ≤ i ∧ i ≤ b) → 0 < cutoff a b i) := by
  constructor
  · intro h
    exact mul_neg_of_pos_of_neg (by omega) (by omega)
  · intro h
    rcases lt_or_ge i a with h1 | h1
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)

private lemma gap_sum {X : Type*} (A : Finset X) (v : Vector X) (m : ℤ) :
    ∑ x ∈ A, defect m (v x) = (∑ x ∈ A, (v x : ℤ)^2) -
      (2*m+1)*(∑ x ∈ A, (v x : ℤ)) + ∑ _x ∈ A, (m^2+m) := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold defect; ring

private lemma cut_sum {X : Type*} (A : Finset X) (v : Vector X) (p : X → ℤ) (a b : ℤ) :
    (∑ x ∈ A, (v x : ℤ) * cutoff a b (p x)) =
    4 * (∑ x ∈ A, (v x : ℤ) * (p x)^2) -
    4 * (a+max (a-1) b) * (∑ x ∈ A, (v x : ℤ) * p x) +
    (2*a-1)*(2*max (a-1) b+1)*(∑ x ∈ A, (v x : ℤ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold cutoff; ring

theorem interval_moments {X : Type*} (A : Finset X) (v w : Vector X) (p : X → ℤ)
    (m a b : ℤ) (interval : ∀ i ∈ A,
      (v i : ℤ) = m + if a ≤ p i ∧ p i ≤ b then 1 else 0)
    (mass : ∑ x ∈ A, (v x : ℤ) = ∑ x ∈ A, (w x : ℤ))
    (first : ∑ x ∈ A, (v x : ℤ) * p x = ∑ x ∈ A, (w x : ℤ) * p x)
    (second : ∑ x ∈ A, (v x : ℤ) * (p x)^2 = ∑ x ∈ A, (w x : ℤ) * (p x)^2) :
    (∑ x ∈ A, (v x : ℤ)^2) ≤ ∑ x ∈ A, (w x : ℤ)^2 ∧
    ((∑ x ∈ A, (v x : ℤ)^2) = ∑ x ∈ A, (w x : ℤ)^2 → ∀ i ∈ A, v i = w i) := by
  have hv : ∑ x ∈ A, defect m (v x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [gap_zero,interval x hx]
    split <;> omega
  have hw : 0 ≤ ∑ x ∈ A, defect m (w x) :=
    Finset.sum_nonneg fun x _ => nat_gap m (w x)
  rw [gap_sum,mass] at hv
  rw [gap_sum] at hw
  refine ⟨by omega,?_⟩
  intro eq
  have zero : ∑ x ∈ A, defect m (w x) = 0 := by rw [gap_sum,← eq]; exact hv
  have good := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nat_gap m (w x))).mp zero
  have norm : ∑ x ∈ A, ((w x : ℤ) - v x) * cutoff a b (p x) = 0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,cut_sum,mass,first,second,sub_self]
  have pt (x) (hx : x ∈ A) :
      0 ≤ ((w x : ℤ) - v x) * cutoff a b (p x) ∧ cutoff a b (p x) ≠ 0 := by
    have h := (gap_zero _ _).mp (good x hx)
    rw [interval x hx]
    split
    · rename_i he
      have s := (signs a b (p x)).1 he
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (by omega) s.le,s.ne⟩
    · rename_i he
      have s := (signs a b (p x)).2 he
      exact ⟨mul_nonneg (by omega) s.le,s.ne'⟩
  intro i hi
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => (pt x hx).1)).mp norm i hi
  have := (mul_eq_zero.mp e).resolve_right (pt i hi).2
  omega

theorem across_layout {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (L : Layout X G) (v w : Vector X) (hv : Profiled L v)
    (he : moment L v = moment L w) :
    energy v ≤ energy w ∧ (energy v = energy w → v = w) := by
  let A := fun g => Finset.univ.filter (fun x => L.group x = g)
  have per (g : G) :
      (∑ i ∈ A g, (v i : ℤ)^2) ≤ ∑ i ∈ A g, (w i : ℤ)^2 ∧
      ((∑ i ∈ A g, (v i : ℤ)^2) = ∑ i ∈ A g, (w i : ℤ)^2 → ∀ i ∈ A g, v i = w i) := by
    obtain ⟨m,a,b,h⟩ := hv g
    have comp (k : Fin 3) := congrFun (congrFun he g) k
    refine interval_moments (A g) v w L.pos m a b
      (fun i hi => h i (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
    · simpa [moment,A] using comp 0
    · simpa [moment,A] using comp 1
    · exact comp 2
  have comp (f : Vector X) : (∑ g, ∑ i ∈ A g, (f i : ℤ)^2) = energy f :=
    Finset.sum_fiberwise _ L.group _
  rw [← comp v,← comp w]
  have le (g : G) (_ : g ∈ Finset.univ) := (per g).1
  refine ⟨Finset.sum_le_sum le,?_⟩
  intro eq
  funext i
  exact (per (L.group i)).2 ((Finset.sum_eq_sum_iff_of_le le).mp eq _ (Finset.mem_univ _))
    i (by simp [A])

theorem pair_of_layouts {X G H : Type*} [Fintype X] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (L : Layout X G) (R : Layout X H) (v w : Vector X)
    (hv : Profiled L v ∨ Profiled R v) (hw : Profiled L w ∨ Profiled R w)
    (e : (moment L v, moment R v) = (moment L w, moment R w)) :
    v = w := by
  obtain ⟨el,er⟩ := Prod.mk.inj e
  have a : energy v ≤ energy w ∧ (energy v = energy w → v = w) :=
    hv.elim (fun q => across_layout L v w q el) (fun q => across_layout R v w q er)
  have b : energy w ≤ energy v :=
    hw.elim (fun q => (across_layout L w v q el.symm).1)
      (fun q => (across_layout R w v q er.symm).1)
  exact a.2 (le_antisymm a.1 b)

open scoped Classical in
theorem tail_counts {V : Type*} (paths : V → V → ℕ) (x r : V) (l : List V) (y : V)
    (chain : TailChain paths r l y) (distinct : l.Nodup) :
    paths x y = paths x r + if x ∈ l then 1 else 0 := by
  induction l generalizing r with
  | nil =>
    rw [TailChain] at chain
    simp [chain]
  | cons z l ih =>
    rw [TailChain] at chain
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp distinct
    rw [ih z chain.2 nd,chain.1 x]
    by_cases h : x = z
    · simp [h,hz]
    · simp [h]

theorem forest_profile {X G V : Type*} (L : Layout X G)
    (paths : V → V → ℕ) (root : G → V) (leaf : X → V) (tail : X → List V)
    (chain : ∀ i, TailChain paths (root (L.group i)) (tail i) (leaf i))
    (distinct : ∀ i, (tail i).Nodup) (x : V)
    (interval : ∀ g, ∃ a b : ℤ, ∀ i, L.group i = g →
      (x ∈ tail i ↔ a ≤ L.pos i ∧ L.pos i ≤ b)) :
    Profiled L (fun i => paths x (leaf i)) := by
  classical
  intro g
  obtain ⟨a,b,h⟩ := interval g
  refine ⟨paths x (root g),a,b,?_⟩
  intro i hi
  dsimp only
  rw [tail_counts paths x _ _ _ (chain i) (distinct i), Nat.cast_add,hi]
  simp [h i hi]

end MuFingerprint
