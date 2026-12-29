module

public import EdgeMuConsensus.Optimize

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

variable {X : Type*} {O : Finset (Vec X)} {u v a b h g : Vec X}
  {p : Tag → Vec X → ℚ} {s t : Table X}

theorem table_bound {X : Type*} (O : Finset (Vec X)) (s : Table X)
    (S : Set X) (hs : S.Nonempty) (uniform : ∀ x ∈ s, foot x.1 = S)
    (bits : ℕ) (limit : ∀ z ∈ O, ∀ i, z i < 2^bits) :
    (thin O s).card ≤ O.card * bits + 1 := by
  let make := fun q : Vec X × ℕ =>
    some (fun i => if i ∈ S then q.1 i / 2^q.2 else 0)
  let candidates := insert none ((O ×ˢ range bits).image make)
  obtain ⟨ht,uniq⟩ := thin_exact O s
  have maps : Set.MapsTo (fun x : Entry X => (signature O x.1).2) ↑(thin O s) ↑candidates := by
    intro x hx
    change (signature O x.1).2 ∈ candidates
    have hw := uniform x (ht.1 hx)
    by_cases vis : visible O x.1
    · simp only [signature, ite_eq_left vis]
      obtain ⟨z,hz,k,hk⟩ := vis
      obtain ⟨j,hj⟩ := hs
      rw [← hw] at hj
      change x.1 j ≠ 0 at hj
      have hlt : k < bits := by
        have he := limit z hz j
        rw [hk j hj] at he
        exact lt_of_not_ge fun hg => (Nat.not_le.mpr he)
          ((Nat.pow_le_pow_right (by decide) hg).trans
            (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj)))
      refine mem_insert_of_mem (mem_image.mpr
        ⟨(z,k), mem_product.mpr ⟨hz,mem_range.mpr hlt⟩, ?_⟩)
      unfold make
      congr 1
      funext i
      by_cases h : x.1 i = 0
      · simp [← hw,foot,h]
      · simp [← hw,foot,h,hk i h,Nat.mul_div_cancel_left _ (show 0 < 2^k by positivity)]
    · simp [signature,vis,candidates]
  have inject : Set.InjOn (fun x : Entry X => (signature O x.1).2) ↑(thin O s) := by
    intro a ha b hb h
    exact uniq a ha b hb (Prod.ext ((uniform _ (ht.1 ha)).trans (uniform _ (ht.1 hb)).symm) h)
  refine (card_le_card_of_injOn _ maps inject).trans ?_
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by rw [card_product,card_range])) _)

theorem multiset_charges {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]
    (weight : I → ℚ) (input : I → K → ℕ) (cost : K → ℕ) (keys : Finset K) :
    profileLoss weight input (fun k => if k ∈ keys then cost k else 0) =
    profileLoss weight input (fun _ => 0) +
      ∑ k ∈ keys, ∑ i, weight i * (|(cost k : ℚ) - input i k| - input i k) := by
  have one (i : I) (k : K) :
      weight i * |((if k ∈ keys then cost k else 0 : ℕ) : ℚ) - input i k| =
        weight i * |((0 : ℕ) : ℚ) - input i k| +
          if k ∈ keys then weight i * (|(cost k : ℚ) - input i k| - input i k) else 0 := by
    by_cases h : k ∈ keys
    · simp [h,abs_of_nonneg,mul_sub]
    · simp [h]
  unfold profileLoss
  simp only [mul_sum,one,sum_add_distrib,sum_ite_mem,univ_inter]
  rw [sum_comm (s := univ) (t := keys)]

end EdgeMuConsensusProof
