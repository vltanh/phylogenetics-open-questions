module

public import Bicomb.RootClassification
public import Bicomb.RootSharp

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {r : RootArray} {x c : Labels}

theorem inserted_symm (r : RootArray) (i j k : ℕ) :
    inserted r.w i j k = inserted r.w j i k := by
  rw [inserted,inserted,r.symm (i+k) j,r.symm i (j+k),add_comm j i]
  ring

theorem inserted_pos (hr : ∀ i j, 0 < r.w i j) (i j k : ℕ) :
    0 < inserted r.w i j k := by
  have := hr (i+k) j
  have := hr i (j+k)
  have := hr (k-1) (i+j+1)
  unfold inserted
  positivity

theorem small_proportion (hr : ∀ i j, 0 < r.w i j) (ht : r.test 0)
    {i j k : ℕ} (hn : i+j+2+k ≤ 6) (hk : 2 ≤ k) :
    inserted r.w i j k = (inserted r.w 0 (i+j) k / r.w 0 (i+j)) * r.w i j := by
  rw [div_mul_eq_mul_div,eq_div_iff (hr _ _).ne']
  by_cases hi : i = 0
  · subst i
    rw [Nat.zero_add]
  by_cases hj : j = 0
  · subst j
    rw [Nat.add_zero,inserted_symm r i 0,r.symm i 0]
  obtain rfl : i = 1 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : k = 2 := by omega
  exact ht

theorem RootWeights.through_six (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) (hr : ∀ i j, 0 < r.w i j) (ht : r.test 0)
    (hn : x.card ≤ 6) (hc : c.Nonempty) (hcx : c ⊂ x) : Eliminate p x c := by
  by_cases h₁ : c.card = 1
  · exact hp.singleton_elimination hs h₁ hcx
  have hc' := Finset.card_pos.mpr hc
  have hsize := Finset.card_sdiff_of_subset hcx.1
  have hle := Finset.card_lt_card hcx
  let s := x \ c
  have hsn := Finset.sdiff_nonempty.mpr hcx.2
  by_cases h₂ : (x \ c).card = 1
  · obtain ⟨i,he⟩ := Finset.card_eq_one.mp h₂
    refine (elimination_of_joint hp hc hcx
      (mul_pos (oddProd_pos (c.card-1)) (hr 0 (c.card-1))) ?_).2
    intro t hb
    have hh : t = {{i}} := by simpa [he,trees_singleton] using mem_trees.mpr hb
    subst t
    have a := joint_by_grafting hp hc hcx hb (d := r.w 0 (c.card-1)) (by
      intro g hg
      have hd : Disjoint ({i}: Labels) c := by rw [← he]; exact Finset.sdiff_disjoint
      have eq : ({i} : Labels) ∪ c = x := by rw [← he,Finset.sdiff_union_of_subset hcx.1]
      rw [Finset.sum_singleton,graft_root (Binary.leaf i)]
      exact (congrArg (fun z => p z (fork {i} c {{i}} g)) eq.symm).trans
        (hw (Binary.leaf i) hg hd))
    rw [a,he,leaf_mass hp,mul_one]
  let d := oddProd (c.card-1) * (inserted r.w 0 (s.card-2) c.card / r.w 0 (s.card-2))
  have hd : 0 < d := mul_pos (oddProd_pos _) (div_pos (inserted_pos hr _ _ _) (hr _ _))
  refine (elimination_of_joint hp hc hcx hd ?_).2
  intro t hb
  suffices h : ∀ {y : Labels} {u : Hierarchy}, Binary y u → y = x \ c →
      mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = u) = d * p y u from h hb rfl
  intro y u hu he
  cases hu with
  | leaf i => exact (h₂ (he ▸ Finset.card_singleton i)).elim
  | @node a b t v ha hb hd' =>
    have e := root_card ha hb hd'
    rw [he] at e
    rw [hw.joint hp hc hcx ha hb hd' he,hw ha hb hd',
      small_proportion hr ht (by omega) (by omega)]
    dsimp [d,s]
    rw [e,Nat.add_sub_cancel,mul_assoc]

/-- Sharpness within fully supported laws that depend only on the root split. -/
theorem root_sharp_threshold :
    ∃ p, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧
      FullSupport p ∧ RootOnly p ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate p x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊂ x → ¬ Eliminate p x c) := by
  let r := RootArray.sharp
  have hp := table_probability r
  have hs := table_sampling r
  have hw : RootWeights (tableLaw r) r.w := table_weights r
  refine ⟨_,hp,table_exchangeable r,hs,table_full RootArray.sharp_pos,⟨_,hw⟩,
    fun _ _ => hw.through_six hp hs RootArray.sharp_pos RootArray.sharp_test,?_⟩
  intro x c hn hc hcx hg
  exact RootArray.sharp_not_test (hw.pair_test hp hc hcx hg hn)

end Bicomb
