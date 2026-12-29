module

public import AnchoredCycle.SwapDefs
public import AnchoredCycle.Ranks

@[expose] public section

namespace AnchoredCycle.Sparse

/-- `lem:swap` Moving a free label past an endpoint changes the circular order. -/
theorem breaks_ordered : breaks ordered := by
  unfold breaks
  decide +kernel

/-- `lem:swap` Swapping neighboring labels in different rows changes the circular order. -/
theorem breaks_swapped (a b : Bool) : breaks (swapped a b) := by
  unfold breaks
  cases a <;> cases b <;> decide +kernel

theorem swap_spec (a b r : Bool) :
    let v := swapped a b r
    (∀ i j : Fin 4, v i = v j → i = j) ∧ (∀ i, v i < 10 ∧ v i ≠ 0) ∧
    sideCondition a (v 0) (v 1) 0 ∧ sideCondition b (v 2) (v 3) 0 := by
  cases a <;> cases b <;> cases r <;> decide +kernel

theorem ordered_spec (r : Bool) :
    let v := ordered r
    (∀ i j : Fin 4, v i = v j → i = j) ∧ (∀ i, v i < 10 ∧ v i ≠ 0) ∧
    middle (v 0) (v 1) (v 2) := by
  cases r <;> decide +kernel

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {a b c d u v x y : α}

omit [Fintype α] in
theorem vec_image {a b c d : α} :
    (univ : Finset (Fin 4)).image ![a,b,c,d] = {a,b,c,d} := by
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} from by decide]
  simp

theorem arrange (hn : [a,b,c,d].Nodup) (he : ({u,v,x,y} : Finset α) = {a,b,c,d})
    {w : Bool → Fin 4 → ℚ} (hb : breaks w)
    (hw : ∀ r, (∀ i j : Fin 4, w r i = w r j → i = j) ∧ (∀ i, w r i < 10 ∧ w r i ≠ 0)) :
    ∃ (f : α → ℚ) (r : Bool), Function.Injective f ∧ (∀ z, f z ≠ 0) ∧
      ¬ alternate (f a) (f b) (f c) (f d) ∧
      f u = w r 0 ∧ f v = w r 1 ∧ f x = w r 2 ∧ f y = w r 3 := by
  let p : Fin 4 → α := ![u,v,x,y]
  have hp : univ.image p = {a,b,c,d} := vec_image.trans he
  have hin : Function.Injective p := by
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← card_image_iff]
    rw [hp, ← show [a,b,c,d].toFinset = {a,b,c,d} by simp, List.toFinset_card_of_nodup hn]
    simp
  obtain ⟨i,_,hi⟩ := mem_image.mp (show a ∈ univ.image p by simp [hp])
  obtain ⟨j,_,hj⟩ := mem_image.mp (show b ∈ univ.image p by simp [hp])
  obtain ⟨k,_,hk⟩ := mem_image.mp (show c ∈ univ.image p by simp [hp])
  obtain ⟨l,_,hl⟩ := mem_image.mp (show d ∈ univ.image p by simp [hp])
  have hnd : [i,j,k,l].Nodup := List.Nodup.of_map p (by simpa only [List.map_cons,
      List.map_nil, hi, hj, hk, hl] using hn)
  obtain ⟨r,hr⟩ := hb i j k l hnd
  obtain ⟨f,hf,hs,hz⟩ := small_ranks hin (show Function.Injective (w r) from fun _ _ => (hw r).1 _ _)
    (hw r).2
  refine ⟨f,r,hf,hz,?_,hs 0,hs 1,hs 2,hs 3⟩
  rwa [← hi,← hj,← hk,← hl,hs,hs,hs,hs]

end AnchoredCycle.Sparse
