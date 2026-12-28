module

public import CuttableEncoding.Pack

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Tableau

variable {d k h : ℕ}

abbrev Cable (d k : ℕ) := Hub × Bool × Hub × Word d k

noncomputable def src (t : Cable d k) : Address (d*k) :=
  (t.1,⟨t.2.1 :: t.2.2.1.1 :: t.2.2.1.2 :: pack t.2.2.2,by simp [pack_len]⟩)

noncomputable def dst (t : Cable d k) : Address (d*k) :=
  (t.1,⟨t.2.1 :: (pack t.2.2.2).reverse ++ [t.2.2.1.1,t.2.2.1.2],by simp [pack_len]⟩)

lemma card_address (d k : ℕ) : Fintype.card (Cable d k) = Fintype.card (Address (d*k)) := by
  simp [Cable,Address,Hub,Word,pow_add,←pow_mul,k.mul_comm d]
  ring

lemma src_inj : Function.Injective (@src d k) := by
  rintro ⟨a,i,⟨u,v⟩,x⟩ ⟨b,j,⟨w,z⟩,y⟩ h
  have ha : a = b := congrArg Prod.fst h
  subst b
  have hh := congrArg (fun t : Address (d*k) => t.2.toList) h
  simp [src,List.Vector.toList] at hh
  obtain ⟨rfl,rfl,rfl,e⟩ := hh
  rw [pack_inj e]

lemma dst_inj : Function.Injective (@dst d k) := by
  rintro ⟨a,i,⟨u,v⟩,x⟩ ⟨b,j,⟨w,z⟩,y⟩ h
  have ha : a = b := congrArg Prod.fst h
  subst b
  have hh := congrArg (fun t : Address (d*k) => t.2.toList) h
  simp [dst,List.Vector.toList] at hh
  obtain ⟨rfl,e⟩ := hh
  obtain ⟨he,hf⟩ := List.append_inj e (by simp [pack_len])
  have := pack_inj (List.reverse_inj.mp he)
  simp at hf
  simp [this,hf]

noncomputable def sources (d k : ℕ) : Cable d k ≃ Address (d*k) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨src_inj,card_address _ _⟩)

noncomputable def targets (d k : ℕ) : Cable d k ≃ Address (d*k) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨dst_inj,card_address _ _⟩)

def mapTag (f : Word d k ≃ Word d k) : Cable d k ≃ Cable d k where
  toFun t := if t.2.1 then (t.2.2.1,true,t.1,f.symm t.2.2.2) else t
  invFun t := if t.2.1 then (t.2.2.1,true,t.1,f t.2.2.2) else t
  left_inv := by rintro ⟨a,i,b,z⟩; cases i <;> simp
  right_inv := by rintro ⟨a,i,b,z⟩; cases i <;> simp

noncomputable def layout (f : Word d k ≃ Word d k) : Address (d*k) ≃ Address (d*k) :=
  (sources d k).symm.trans ((mapTag f).trans (targets d k))

lemma src_close (a b c : Hub) (i j : Bool) (x y : Word d k) (t : ℕ) (ht : t ≤ d)
    (h : ∀ i : Fin d, t ≤ i.val → x i = y i) :
    Close (src (a,i,b,x)) (src (a,j,c,y)) (t*k+3) := by
  refine ⟨rfl,?_⟩
  simpa [src,List.Vector.toList] using drop_chunk ht h

lemma dst_close (a b : Hub) (x y : Word d k) (t : ℕ) (ht : t ≤ d)
    (h : ∀ i : Fin d, i.val < t → x i = y i) :
    Close (dst (a,false,b,x)) (dst (a,true,b,y)) ((d-t)*k+1) := by
  have le (z : Word d k) : (d-t)*k ≤ (pack z).reverse.length := by
    rw [List.length_reverse,pack_len]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine ⟨rfl,?_⟩
  simp only [dst,List.Vector.toList,List.cons_append,List.drop_succ_cons]
  rw [List.drop_append_of_le_length (le x),List.drop_append_of_le_length (le y),
    drop_reverse ht h]

lemma has_shortcut {f : Word d k ≃ Word d k} (mix : Mixer f)
    (s : ℕ) (large : s+5 ≤ k) : Shortcut s (layout f) := by
  intro x y
  obtain ⟨⟨a,i,b,z⟩,rfl⟩ := (sources d k).surjective x
  obtain ⟨⟨c,j,e,w⟩,rfl⟩ := (sources d k).surjective y
  obtain ⟨t,u,v,r,lt,ht,hu,eq⟩ := mix z w
  refine ⟨sources d k (a,false,c,v),sources d k (c,true,a,f r),t*k+3,u*k+3,
    (d-(t+u+1))*k+1,src_close _ _ _ _ _ _ _ _ (by omega) (fun _ h => (ht _ h).symm),
    src_close _ _ _ _ _ _ _ _ (by omega) (fun _ h => (hu _ h).symm),?_,?_⟩
  · simp only [layout,Equiv.trans_apply,Equiv.symm_apply_apply,mapTag,Equiv.coe_fn_mk,
      Bool.false_eq_true,↓reduceIte]
    exact dst_close a c v r _ (by omega) (fun i hi => eq i (by omega))
  have bound := congrArg (· * k) (Nat.sub_add_cancel (show t+u+1 ≤ d by omega))
  simp only [Nat.add_mul,one_mul] at bound
  omega

lemma shortcut_exists (s : ℕ) : ∃ (h : ℕ) (p : Address h ≃ Address h), Shortcut s p := by
  obtain ⟨d,f,h⟩ := exists_mixer (s+5)
  exact ⟨_,_,has_shortcut h s le_rfl⟩

end Switch

end CuttableEncodingProof
