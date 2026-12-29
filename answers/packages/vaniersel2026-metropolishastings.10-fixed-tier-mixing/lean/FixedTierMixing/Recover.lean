module

public import FixedTierMixing.Encoding

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k p q v t a : ℕ} {A : ArcBag}

lemma rename_edge (σ : Equiv.Perm ℕ) (e : (p,q) ∈ A) : (σ p,σ q) ∈ rename σ A :=
  Multiset.mem_map.mpr ⟨_,e,rfl⟩

lemma rename_growth (σ : Equiv.Perm ℕ) (A : ArcBag) (v t a : ℕ) :
    rename σ (grow A v t a) = grow (rename σ A) (σ v) (σ t) (σ a) := by
  simp only [rename,grow,redirect,arc,Multiset.map_add,Multiset.map_singleton,
    Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  rintro ⟨x,y⟩ _
  by_cases h : y = v <;> simp [bump,h,σ.injective.eq_iff]

lemma unredirect (A : ArcBag) (v t : ℕ) (fresh : t ∉ A.map Prod.snd) :
    redirect (redirect A v t) t v = A := by
  rw [redirect,redirect,Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id A]
  apply Multiset.map_congr rfl
  rintro ⟨x,y⟩ h
  have ne : y ≠ t := fun e => fresh (Multiset.mem_map.mpr ⟨_,h,e⟩)
  by_cases e : y = v <;> simp [bump,e,ne]

lemma cancel_growth (A B : ArcBag) (v t a : ℕ)
    (fa : t ∉ A.map Prod.snd) (fb : t ∉ B.map Prod.snd)
    (eq : grow A v t a = grow B v t a) : A = B := by
  have h : redirect A v t = redirect B v t :=
    add_right_cancel (add_right_cancel eq)
  rw [← unredirect A v t fa,h,unredirect B v t fb]

lemma last_sibling (w : Word (k+1)) (c : ℕ)
    (e : (2*k+2,c) ∈ encode (k+1) w) : c = target w ∨ c = 2*k+3 := by
  rw [encode,grow] at e
  simp only [arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,
    true_and] at e
  rcases e with (h|eq)|eq
  · obtain ⟨⟨x,y⟩,h,r⟩ := Multiset.mem_map.mp h
    have he : x = 2*k+2 := congrArg Prod.fst r
    have hx : x ∈ branches k := by
      rw [← (encoded_tree k (initialPart w)).tails]
      exact Multiset.mem_map.mpr ⟨_,h,rfl⟩
    have := tail_bound k x hx
    omega
  · exact .inl eq
  · exact .inr eq

lemma recover_last (σ : Equiv.Perm ℕ) (x y : Word (k+1))
    (leaf : σ (2*k+3) = 2*k+3) (eq : rename σ (encode (k+1) x) = encode (k+1) y) :
    σ (2*k+2) = 2*k+2 ∧ σ (target x) = target y ∧
    rename σ (encode k (initialPart x)) = encode k (initialPart y) := by
  have edges (w : Word (k+1)) : (2*k+2,2*k+3) ∈ encode (k+1) w ∧
      (2*k+2,target w) ∈ encode (k+1) w := by simp [encode,grow,arc]
  have he := rename_edge σ (edges x).1
  rw [eq,leaf] at he
  have split := unique_incoming (by rw [(encoded_tree _ y).heads]; exact roster_nodup _)
    he (edges y).1
  have hp := rename_edge σ (edges x).2
  rw [eq,split] at hp
  have choice : σ (target x) = target y := by
    rcases last_sibling y _ hp with h|h
    · exact h
    have bad := σ.injective (h.trans leaf.symm)
    have := (mem_roster k _).mp (target_ok x)
    omega
  refine ⟨split,choice,?_⟩
  rw [encode,rename_growth,split,choice,leaf,encode] at eq
  refine cancel_growth _ _ _ _ _ ?_ ?_ eq
  · intro h
    obtain ⟨⟨u,v⟩,hm,r⟩ := Multiset.mem_map.mp h
    obtain ⟨⟨i,j⟩,h',e⟩ := Multiset.mem_map.mp hm
    have ej : σ j = 2*k+2 := (congrArg Prod.snd e).trans r
    have hj := σ.injective (ej.trans split.symm)
    have m : j ∈ roster k := by
      rw [← (encoded_tree k (initialPart x)).heads]
      exact Multiset.mem_map.mpr ⟨_,h',rfl⟩
    rw [mem_roster] at m
    omega
  rw [(encoded_tree _ _).heads,mem_roster]
  omega

end FixedTierMixing.Proof
