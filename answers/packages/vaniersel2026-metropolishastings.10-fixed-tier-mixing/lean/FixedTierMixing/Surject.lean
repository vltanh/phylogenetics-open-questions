module

public import FixedTierMixing.Shrink

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

lemma rename_comp (σ τ : Equiv.Perm ℕ) (A : ArcBag) :
    rename (σ.trans τ) A = rename τ (rename σ A) := by
  simp [rename,Multiset.map_map]

lemma append_word {k c : ℕ} (x : Word k) (hc : c ∈ roster k) :
    ∃ y : Word (k+1), encode (k+1) y = grow (encode k x) c (2*k+2) (2*k+3) := by
  rw [mem_roster] at hc
  let v : Fin (2*(Fin.last k).val+1) := ⟨c-1,by rw [Fin.val_last]; omega⟩
  let y : Word (k+1) := Fin.snoc (α := fun j => Fin (2*j.val+1)) x v
  have p : initialPart y = x := by funext i; simp [initialPart,y]
  have t : target y = c := by simp [target,y,v]; omega
  exact ⟨y,by rw [encode,p,t]⟩

lemma coded {k : ℕ} {A : ArcBag} (tree : TreeOn (roster k) (branches k) A) :
    ∃ w : Word k, ∃ σ : Equiv.Perm ℕ, σ 0 = 0 ∧ (∀ i, σ (2*i+1) = 2*i+1) ∧
      (∀ i, 2*k+1 < i → σ i = i) ∧ rename σ A = encode k w := by
  induction k generalizing A with
  | zero =>
    have h : 1 ∈ A.map Prod.snd := by rw [tree.heads,roster]; simp
    obtain ⟨p,B,rfl⟩ := host_of_mem h
    have eq := tree.heads
    simp [roster,arc] at eq
    subst B
    have t := tree.tails
    simp [branches,arc] at t
    subst p
    exact ⟨fun i => Fin.elim0 i,Equiv.refl _,rfl,fun _ => rfl,fun _ _ => rfl,
      by simp [rename,encode,arc]⟩
  | succ k ih =>
    have h : 2*k+3 ∈ A.map Prod.snd := by rw [tree.heads,mem_roster]; omega
    obtain ⟨p,B,eq⟩ := host_of_mem h
    have e : (p,2*k+3) ∈ A := by rw [eq]; simp [arc]
    obtain ⟨pos,up,parity⟩ := internal_last tree e
    let τ := Equiv.swap p (2*k+2)
    have root : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have labels (i) : τ (2*i+1) = 2*i+1 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have big (i : ℕ) (h : 2*(k+1)+1 < i) : τ i = i :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have last : τ (2*k+3) = 2*k+3 := by
      rw [show 2*k+3 = 2*(k+1)+1 by omega]
      exact labels _
    have ht := rename_edge τ e
    rw [last,show τ p = 2*k+2 from Equiv.swap_apply_left ..] at ht
    obtain ⟨C,c,sm,hc,growEq⟩ :=
      growth_decomposition (exchange_split tree pos up parity) ht
    obtain ⟨w,σ,h₀,lab,bound,he⟩ := ih sm
    have mem : σ c ∈ roster k := by
      rw [← (encoded_tree _ w).heads,← he]
      rw [← sm.heads] at hc
      obtain ⟨⟨x,y⟩,hy,rfl⟩ := Multiset.mem_map.mp hc
      exact Multiset.mem_map.mpr ⟨_,rename_edge σ hy,rfl⟩
    obtain ⟨y,hy⟩ := append_word w mem
    refine ⟨y,τ.trans σ,?_,?_,?_,?_⟩
    · rw [Equiv.trans_apply,root,h₀]
    · intro i
      rw [Equiv.trans_apply,labels,lab]
    · intro i hi
      rw [Equiv.trans_apply,big i hi,bound _ (by omega)]
    rw [rename_comp,growEq,rename_growth,he,hy,bound (2*k+2) (by omega),
      bound (2*k+3) (by omega)]

/-- `lem:word` -/
theorem tree_codes (k : ℕ) (A : ArcBag) (tree : TreeOn (roster k) (branches k) A) :
    ∃! w : Word k, LabelledIso A (encode k w) := by
  obtain ⟨w,σ,r,l,_,e⟩ := coded tree
  refine ⟨w,⟨σ,r,l,e⟩,?_⟩
  rintro x ⟨τ,t,m,h⟩
  apply code_unique
  refine ⟨τ.symm.trans σ,?_,?_,?_⟩
  · rw [Equiv.trans_apply,show τ.symm 0 = 0 from τ.symm_apply_eq.mpr t.symm,r]
  · intro i
    rw [Equiv.trans_apply,show τ.symm (2*i+1) = 2*i+1 from τ.symm_apply_eq.mpr (m i).symm,l]
  rw [← h,← rename_comp,show τ.trans (τ.symm.trans σ) = σ by ext; simp]
  exact e

end FixedTierMixing.Proof
