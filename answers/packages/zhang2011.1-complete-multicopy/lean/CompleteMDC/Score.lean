module
public import CompleteMDC.Reward
public import CompleteMDC.Counts
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [DecidableEq A]

theorem inside (g : Tree A) (C : Finset A) (h : support g ⊆ C) :
    lineages C g = 1 := by
  cases g with
  | leaf x =>
    have : x ∈ C := h (by simp [support])
    simp [lineages,this]
  | fork l r =>
    rw [support] at h
    rw [lineages,ite_eq_left h]

theorem count (g : Tree A) (C : Finset A) :
    copies C g = lineages C g + joins C g := by
  induction g with
  | leaf => simp [copies,joins,lineages]
  | fork l r il ir =>
    rw [copies,joins,lineages,il,ir]
    split
    next h =>
      have x := inside l C (subset_union_left.trans h)
      have y := inside r C (subset_union_right.trans h)
      omega
    omega

theorem visible (g : Tree A) (C : Finset A) (h : 0 < copies C g) :
    0 < lineages C g := by
  induction g with
  | leaf => exact h
  | fork l r il ir =>
    rw [copies] at h
    rw [lineages]
    split
    · omega
    rcases (show 0 < copies C l ∨ 0 < copies C r by omega) with a|b
    · have := il a
      omega
    have := ir b
    omega

theorem extra (g : Tree A) (C : Finset A) (k : ℕ) (pk : 0 < k) (h : copies C g = k) :
    ((lineages C g - 1 : ℕ) : ℝ) = (k:ℝ)-1-joins C g := by
  have u := visible g C (h.symm ▸ pk)
  rw [Nat.cast_sub (by omega)]
  have v := count g C
  have e : (k:ℝ) = (lineages C g:ℝ)+joins C g := by exact_mod_cast h.symm.trans v
  push_cast
  linarith

theorem perEdge {I : Type} [Fintype I] [Nonempty I] (g : I → Tree A) (s : Tree A)
    (h : ∀ i, copies (support s) (g i) = size s) :
    (∑ i, ((lineages (support s) (g i) - 1 : ℕ) : ℝ)) =
      Fintype.card I * ((size s : ℝ)-1-average g s) := by
  have a := Fintype.card_pos (α := I)
  have p : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [fun i => extra (g i) _ _ (leaves s) (h i),sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,average]
  field_simp

theorem profile {I : Type} [Fintype I] [Nonempty I] (g : I → Tree A) (s : Tree A)
    (h : ∀ i, complete (g i) s) :
    (∑ i, (score (g i) s : ℝ)) = Fintype.card I * proper (average g) s := by
  induction s with
  | leaf => simp [score,proper]
  | fork l r il ir =>
    simp only [score,proper,Nat.cast_add,sum_add_distrib]
    rw [il (fun i => (h i).2.2.1),ir (fun i => (h i).2.2.2),
      perEdge g l (fun i => (h i).1),perEdge g r (fun i => (h i).2.1)]
    ring

end CompleteMDC
