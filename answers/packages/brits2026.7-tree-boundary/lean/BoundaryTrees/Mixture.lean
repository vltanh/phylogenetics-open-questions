module

public import BoundaryTrees.Bridge

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {B : Block X} {D : Law} {p : Bool}
    {c : N.Core} {r : X → Character}

lemma weights_sum {n : ℕ} (x : Fin n → ℝ) : ∑ w, weight x w = 1 := by
  rw [show (∑ w, weight x w) = ∏ i, ∑ b, chance (x i) b from
    (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => chance (x i) b)).symm]
  exact prod_eq_one (fun _ _ => by simp [chance])

lemma weights_nonneg {n : ℕ} {x : Fin n → ℝ} (m : ∀ i, permitted p (x i)) (w : Fin n → Bool) :
    0 ≤ weight x w := by
  refine prod_nonneg (fun i _ => ?_)
  rw [chance]
  split
  · exact (m i).1
  exact sub_nonneg.mpr (m i).2.1

lemma Setting.valid.healthy_table {b : Setting B} (m : b.valid D p) : healthy b.table := by
  constructor
  · have eq (w) : b.word w 0 = 1 := by
      refine prod_eq_one fun e _ => ?_
      simp [factor,(m.2 e).1.1.1]
    simp only [table,eq,mul_one,weights_sum]
  intro g
  have pos (w) : 0 < b.word w g :=
    prod_pos (fun e _ => (m.2 e).1.1.2 _)
  have hn (w) := weights_nonneg m.1 w
  have some : ∃ w, 0 < weight b.mix w := by
    by_contra! bad
    have eq (w) : weight b.mix w = 0 := le_antisymm (bad w) (hn w)
    have s := weights_sum b.mix
    simp [eq] at s
  obtain ⟨w,hw⟩ := some
  exact sum_pos' (fun v _ => mul_nonneg (hn v) (pos v).le)
    ⟨w,mem_univ _,mul_pos hw (pos w)⟩

variable [Fintype X]

lemma Network.valid.healthy_core (h : N.valid D p c) : healthy (N.core c) := by
  refine ⟨?_,fun g => prod_pos fun i _ => ((h i).healthy_table.2 _)⟩
  refine prod_eq_one fun i _ => ?_
  have z : groupSum (N.block i).port 0 = 0 := by funext j;simp [groupSum]
  rw [z]
  exact (h i).healthy_table.1

/-- `lem:mix` Independent block switchings expand the product of the local tables. -/
theorem Proof.mix {X : Type} [Fintype X] (N : Network X) (c : N.Core)
    (a : Finset X → Spectrum) :
    N.mixture c a = extend (N.core c) N.free a := by
  funext g
  unfold Network.mixture extend Network.core Setting.table
  simp only [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (κ := fun i => Fin (N.block i).events → Bool)
    (fun i w => weight (c i).mix w * (c i).word w (groupSum (N.block i).port g))]

variable [DecidableEq X]

lemma Network.image_iff (Q : Signal X) :
    Q ∈ N.image D p ↔ ∃ c, N.valid D p c ∧ Q ∈ D.slice N.free (N.core c) := by
  constructor
  · rintro ⟨c,a,v,h,e⟩
    exact ⟨c,v,a,h,e.trans (Proof.mix N c a)⟩
  rintro ⟨c,v,a,h,e⟩
  exact ⟨c,a,v,h,e.trans (Proof.mix N c a).symm⟩

lemma Network.image_healthy {Q : Signal X} (h : Q ∈ N.image D p) : healthy Q := by
  obtain ⟨c,v,a,k,rfl⟩ := (image_iff _).mp h
  exact v.healthy_core.extend N.free fun s m => ((k s).in m).1.1

end
end BoundaryTrees
