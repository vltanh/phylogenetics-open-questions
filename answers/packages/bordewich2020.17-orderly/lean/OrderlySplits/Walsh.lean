module
public import OrderlySplits.Invariant
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset
variable {h : ℕ} {s t x y : Cube h}

theorem walsh_orderly (h : ℕ) : orderly (characterCuts h) := by
  intro D g
  have d := (characters_stationary g).orderDelta
  let f := delta D 0
  let c := fun s => (-2 * transform f s) / Fintype.card (Cube h)
  let w := Function.extend fiber c (fun _ => 0)
  have e (s : Cube h) : w (fiber s) = c s := (fiber_inj h).extend_apply _ _ _
  refine ⟨w,?_,?_⟩
  · intro A m
    obtain ⟨s,n,rfl⟩ := character_elim m
    have t := quad_delta n D
    rw [d.form] at t
    have z : transform f s ≤ 0 :=
      nonpos_of_mul_nonpos_right t (by positivity)
    rw [e]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) z) (by positivity)
  have z : f 0 = 0 := by simp [f,delta]
  funext x y
  change delta D x y = ∑ A ∈ (univ.erase (0 : Cube h)).image fiber, w A * cut A x y
  rw [sum_image (fiber_inj h).injOn,sum_erase_eq_sub (mem_univ _)]
  simp only [e,cut_fiber 0,chi_start,sub_self,zero_div,mul_zero,sub_zero]
  rw [from_transform f z x y]
  exact (d.sum x y).symm

theorem walsh_triple (h : ℕ) (large : 2 ≤ h) : crossingTriple (characterCuts h) := by
  let i : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨1,by omega⟩
  have n : i ≠ j := fun e => absurd (congrArg Fin.val e) (show (0:ℕ) ≠ 1 by decide)
  let s : Cube h := Pi.single i 1
  let t : Cube h := Pi.single j 1
  have a (x : Cube h) : x ∈ fiber s ↔ x i = 1 := by
    simp only [fiber,mem_filter,mem_univ,true_and,s,parity_symm _ x,parity_basis]
  have b (x : Cube h) : x ∈ fiber t ↔ x j = 1 := by
    simp only [fiber,mem_filter,mem_univ,true_and,t,parity_symm _ x,parity_basis]
  have k : s ≠ 0 := fun e => by simpa [s] using congrFun e i
  have l : t ≠ 0 := fun e => by simpa [t] using congrFun e j
  have m : s + t ≠ 0 := fun e => by simpa [s,t,n] using congrFun e i
  have c : Cross (fiber s) (fiber t) := by
    refine ⟨card_pos.mpr ⟨s+t,?_⟩,card_pos.mpr ⟨s,?_⟩,
      card_pos.mpr ⟨t,?_⟩,card_pos.mpr ⟨0,?_⟩⟩
    all_goals
      simp only [mem_inter,mem_compl,a,b]
      simp [s,t,n,n.symm]
  refine ⟨_,_,_,_,c.grid,?_,?_,?_⟩
  · rw [grid_row];exact Or.inl (mem_character k)
  · rw [grid_col];exact Or.inl (mem_character l)
  have e : (fiber s ∩ (fiber t)ᶜ) ∪ ((fiber s)ᶜ ∩ fiber t) = fiber (s+t) := by
    ext x
    simp only [mem_union,mem_inter,mem_compl,fiber,mem_filter,mem_univ,true_and,
      parity_symm _ x,parity_add]
    rcases bit (parity x s) with u|u <;> rcases bit (parity x t) with v|v <;>
      simp [u,v,show (1 : ZMod 2) + 1 = 0 by decide]
  rw [e];exact Or.inl (mem_character m)

theorem walsh_family (h : ℕ) (large : 2 ≤ h) :
    proper (characterCuts h) ∧ (characterCuts h).card = 2^h - 1 ∧
    independent (characterCuts h) ∧ orderly (characterCuts h) ∧ ¬circular (characterCuts h) := by
  refine ⟨?_,?_,walsh_independent h,walsh_orderly h,
    fun c => c.no_triple (walsh_triple h large)⟩
  · intro A m
    obtain ⟨s,n,rfl⟩ := character_elim m
    obtain ⟨i,k⟩ := nonzero_bit n
    refine ⟨⟨Pi.single i 1,by simp [fiber,parity_basis,k]⟩,?_⟩
    intro g
    have z : 0 ∈ fiber s := g.symm ▸ mem_univ _
    have w : parity s 0 = 1 := (mem_filter.mp z).2
    simp [parity] at w
  change ((univ.erase (0 : Cube h)).image fiber).card = _
  rw [card_image_of_injective _ (fiber_inj h),card_erase_of_mem (mem_univ _),card_univ]
  simp [Cube]

end OrderlySplits
