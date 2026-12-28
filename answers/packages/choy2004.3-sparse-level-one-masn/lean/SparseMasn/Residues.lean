module

public import SparseMasn.Ranks

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


variable {B S : Finset (Fin v)} {b₀ r₀ k : ℕ}

theorem seed_mark (e : N.Edge x y) (p : N.rank x < k) (q : k ≤ N.rank y) :
    y ∈ N.seeds b₀ (k % b₀) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,mem_biUnion.mpr ⟨x,mem_par.mpr e,mem_image.mpr ?_⟩⟩
  exact ⟨k - (N.rank x + 1),mem_range.mpr (by omega),
    congrArg (· % b₀) (by omega)⟩

theorem span_residue {a z : ℕ} (l : a + b₀ ≤ z) (lt : r₀ < b₀) :
    ∃ k, a < k ∧ k ≤ z ∧ k % b₀ = r₀ := by
  have a' := Nat.mod_lt a (show 0 < b₀ by omega)
  by_cases h : a % b₀ < r₀
  · refine ⟨a + (r₀ - a % b₀),by omega,by omega,?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h.le,Nat.mod_eq_of_lt lt]
  · refine ⟨a + (r₀ + b₀ - a % b₀),by omega,by omega,?_⟩
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt lt]

theorem local_miss (su : N.seeds b₀ r₀ ⊆ B) (p : Reaches (N.LocalEdge B) x y)
    (le : k ≤ N.rank y) (hit : k % b₀ = r₀) : k ≤ N.rank x := by
  apply p.induct (P := fun z => k ≤ N.rank z) le
  intro a b e ih
  by_contra bad
  exact e.2 (su (hit ▸ seed_mark e.1 (by omega) ih))

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d lev

theorem total_residues (b : ℕ) : ∑ y, #(N.residue_set b y) ≤ 4 * v := by
  have point : ∀ y, #(N.residue_set b y) ≤ 2 * (#(N.arms y) + 1) := by
    intro y
    unfold residue_set
    apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _ ∈ N.parents y, (#(N.arms y) + 1) := by
        apply sum_le_sum
        intro x hx
        exact le_trans card_image_le (by rw [card_range]; exact jump d lev (mem_par.mp hx))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id]
        exact Nat.mul_le_mul_right _ (parents_le d _)
  apply le_trans (sum_le_sum (fun y _ => point y))
  rw [← mul_sum,sum_add_distrib]
  have h : ∑ _ : Fin v, (1 : ℕ) = v := by simp
  have k := arm_total d lev
  omega

theorem sparse_seeds (b : ℕ) (hb : 0 < b) :
    ∃ r < b, b * #(N.seeds b r) ≤ 4 * v := by
  obtain ⟨r,hr,hle⟩ := exists_min_image (range b) (fun r => #(N.seeds b r))
    (nonempty_range_iff.mpr hb.ne')
  refine ⟨r,mem_range.mp hr,?_⟩
  have t : b * #(N.seeds b r) = ∑ _ ∈ range b, #(N.seeds b r) := by simp
  rw [t]
  apply le_trans (sum_le_sum hle)
  unfold seeds
  simp only [card_filter]
  rw [sum_comm]
  apply le_trans _ (total_residues d lev b)
  apply sum_le_sum
  intro y _
  rw [← card_filter]
  exact card_le_card (fun _ h => (mem_filter.mp h).2)

theorem nearby_bound (su : N.seeds b₀ r₀ ⊆ B) (lt : r₀ < b₀) (y : Fin v) :
    #(N.nearby B y) ≤ 2 * b₀ := by
  let f := fun i => N.layer y (N.rank y - i)
  have sub : N.nearby B y ⊆ (range b₀).biUnion f := by
    intro x hx
    have p := (mem_filter.mp hx).2
    have b : N.Below x y := p.map id (fun e => e.1)
    have len : N.rank y - N.rank x < b₀ := by
      by_contra bad
      obtain ⟨k,u,v,t⟩ := span_residue (a := N.rank x) (z := N.rank y) (by omega) lt
      exact u.not_ge (local_miss su p v t)
    have j : N.rank x ≤ N.rank y := below_rank d b
    exact mem_biUnion.mpr ⟨_,mem_range.mpr len,mem_filter.mpr ⟨mem_anc.mpr b,by omega⟩⟩
  exact le_trans (card_le_card sub) (le_trans card_biUnion_le
    (le_trans (sum_le_sum (fun i _ => layer_bound d lev y (N.rank y - i)))
      (by simp [Nat.mul_comm])))

end Network

end SparseMasn
