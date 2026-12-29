module

public import PairedMarkers.Lumping
public import PairedMarkers.Merger
public import PairedMarkers.Maximum

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ}
variable {M : Model S K}

omit [Fintype K] in
private theorem pair_nonneg (hM : M.Valid) (x : K → ℕ)
    (y : Option (K → ℕ)) (a b : K) :
    0 ≤ multiplicity x a b * collision M x y a b := by
  apply mul_nonneg
  · unfold multiplicity
    split <;> positivity
  unfold collision
  cases (M.combine a b) <;> cases y <;> simp only <;> try first | exact le_rfl | exact hM.1.le
  · exact mul_nonneg hM.1.le (sub_nonneg.mpr (hM.2.2.2.2.2 a b).2)
  split <;> first | exact le_rfl | exact mul_nonneg hM.1.le (hM.2.2.2.2.2 a b).1.le

private theorem lower (hM : M.Valid) (x : K → ℕ) (y : Option (K → ℕ)) (a b : K) :
    multiplicity x a b * collision M x y a b ≤ intensity M x y := by
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hM.2.1 _ _ k))
  exact (single_le_sum (fun i _ => pair_nonneg hM x y a i) (mem_univ b)).trans
    (single_le_sum (fun j _ => sum_nonneg (fun i _ => pair_nonneg hM x y j i)) (mem_univ a))

theorem intensity_nonneg (hM : M.Valid) (x : K → ℕ) (y : Option (K → ℕ)) :
    0 ≤ intensity M x y :=
  add_nonneg (sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hM.2.1 _ _ k)))
    (sum_nonneg (fun a _ => sum_nonneg (fun b _ => pair_nonneg hM x y a b)))

theorem root_progress (hM : M.Valid) (seen : S → Bool) (x : Legal n M seen)
    (nt : ¬Stop M seen x.val) :
    0 < intensity M (multisetOf x.val) none ∨
    ∃ y : Legal n M seen, (∑ k, multisetOf y.val k) < ∑ k, multisetOf x.val k ∧
      0 < rateMatrix M x.val y.val := by
  classical
  obtain ⟨s,a,b,ca,cb,pa,pb,pab⟩ := available_pair M seen x.val x.property nt
  have m : 0 < multiplicity (multisetOf x.val) a b := by
    unfold multiplicity
    split
    · exact Nat.cast_pos.mpr (Nat.choose_pos (pab (by assumption)))
    exact div_pos (mul_pos (Nat.cast_pos.mpr pa) (Nat.cast_pos.mpr pb)) (by norm_num)
  cases eq : M.combine a b with
  | none =>
    left
    have c : collision M (multisetOf x.val) none a b = M.c := by simp [collision,eq]
    apply lt_of_lt_of_le _ (lower hM _ _ a b)
    rw [c]
    exact mul_pos m hM.1
  | some d =>
    right
    obtain ⟨y,hy,step,rank⟩ := merger_target M hM seen x.val x.property a b d
      ⟨s,by rw [hM.2.2.2.1 a b d eq s,ca,cb]; rfl⟩ pa pb pab eq
    have lt : (∑ k, multisetOf y k) < ∑ k, multisetOf x.val k := by omega
    have ne : x.val ≠ y := by intro e; rw [e] at lt; exact lt.false
    have c : collision M (multisetOf x.val) (some (multisetOf y)) a b = M.c * M.accept a b := by
      simp [collision,eq,step]
    refine ⟨⟨y,hy⟩,lt,?_⟩
    change 0 < rateMatrix M x.val y
    rw [rateMatrix,ite_eq_right ne]
    apply lt_of_lt_of_le _ (lower hM _ _ a b)
    rw [c]
    exact mul_pos m (mul_pos hM.1 (hM.2.2.2.2.2 a b).1)

theorem row_deficit (hM : M.Valid) (seen : S → Bool) (x : Legal n M seen) :
    letI := Fintype.ofFinite (Legal n M seen)
    (∑ y : Legal n M seen, rateMatrix M x.val y.val) ≤ -intensity M (multisetOf x.val) none := by
  classical
  let _ := Fintype.ofFinite (Legal n M seen)
  let w := fun y : Box K n => intensity M (multisetOf x.val) (some (multisetOf y))
  let kill := intensity M (multisetOf x.val) none
  have wn (y) : 0 ≤ w y := intensity_nonneg hM _ _
  have restricted : (∑ y : Legal n M seen, w y.val) ≤ ∑ y, w y := by
    let U := univ.filter (Allowed M seen : Box K n → Prop)
    have hu : ∀ y, y ∈ U ↔ Allowed M seen y := by simp [U]
    rw [← sum_subtype U hu w]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => wn i)
  have point (y : Legal n M seen) : rateMatrix M x.val y.val ≤
      w y.val - (if x = y then (∑ z, w z) + kill else 0) := by
    by_cases e : x=y
    · subst y
      rw [rateMatrix,ite_eq_left rfl,ite_eq_left rfl]
      change -(∑ z, w z) - kill ≤ w x.val - ((∑ z,w z)+kill)
      linarith [wn x.val]
    have h : x.val ≠ y.val := fun q => e (Subtype.ext q)
    rw [rateMatrix,ite_eq_right h,ite_eq_right e,sub_zero]
  refine (sum_le_sum (fun y _ => point y)).trans ?_
  rw [sum_sub_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true]
  change _ ≤ -kill
  linarith

theorem unique_harmonic (hM : M.Valid) (seen : S → Bool) (b : ℝ) :
    ∃! h, Harmonic (n := n) M seen b h := by
  classical
  let _ := Fintype.ofFinite (Legal n M seen)
  apply dirichlet (fun x y : Legal n M seen => rateMatrix M x.val y.val)
    (fun x => Stop M seen x.val) (fun x => ∑ i, multisetOf x.val i) _ _ _ b
  · intro x y ne
    have h : x.val ≠ y.val := fun e => ne (Subtype.ext e)
    rw [rateMatrix,ite_eq_right h]
    exact intensity_nonneg hM _ _
  · intro x
    exact (row_deficit hM seen x).trans (neg_nonpos.mpr (intensity_nonneg hM _ _))
  intro x nt
  rcases root_progress hM seen x nt with h|h
  · exact Or.inl ((row_deficit hM seen x).trans_lt (neg_neg_of_pos h))
  exact Or.inr h

private theorem paired_matrix (R : Rates) (x y : Counts n) :
    rateMatrix (paired R) x y = generator R x y := by
  unfold rateMatrix generator
  simp only [paired_intensity]
  rfl

theorem paired_system (R : Rates) (seen : Site → Bool)
    (h : {x : Counts n // ∀ s, Permitted x s seen} → ℝ) :
    Harmonic (paired R) seen (rootFactor seen) h ↔ RootSolution R seen h := by
  unfold RootSolution Harmonic
  simp only [paired_matrix]
  rfl

theorem unique_root_solution (n : ℕ) (R : Rates) (hR : R.Valid)
    (seen : Site → Bool) :
    ∃! h, RootSolution (n := n) R seen h := by
  obtain ⟨h,yes,only⟩ := unique_harmonic (n := n) (paired_valid R hR) seen (rootFactor seen)
  exact ⟨h,(paired_system R seen h).mp yes,fun y hy => only y ((paired_system R seen y).mpr hy)⟩

end PairedMarkers.Proof
