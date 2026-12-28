module
public import BinaryRealization
public import OrderWords
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange

@[expose] public noncomputable section
namespace BinaryRealization

open Finset NetworkRankings
attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] [DecidableEq A] (D : A → A → Prop)

def reverseWord (e : A ≃ Fin (Fintype.card A)) : List A :=
  (List.ofFn fun i => e.symm i).reverse

theorem reverse_word_iff (irr : ∀ a, ¬D a a) (e : A ≃ Fin (Fintype.card A)) :
    reverseWord e ∈ words D univ ↔ ∀ a b, D a b → e a < e b := by
  rw [mem_words]
  simp only [reverseWord,List.nodup_reverse,List.nodup_ofFn,List.mem_reverse,List.mem_ofFn,
    List.pairwise_reverse,List.pairwise_ofFn,mem_univ,iff_true]
  constructor
  · rintro ⟨_,_,ordered⟩ a b ab
    rcases lt_trichotomy (e a) (e b) with h|h|h
    · exact h
    · exact (irr a (e.injective h ▸ ab)).elim
    · exact (ordered h (by simpa using ab)).elim
  · intro ord
    refine ⟨e.symm.injective,e.symm.surjective,?_⟩
    intro i j ij back
    have bad := ord _ _ back
    simp only [Equiv.apply_symm_apply] at bad
    exact ij.not_gt bad

omit [DecidableEq A] in
theorem reverse_word_injective : Function.Injective (reverseWord (A:=A)) := by
  intro f g eq
  have ff : (fun i => f.symm i)=(fun i => g.symm i) :=
    List.ofFn_injective (List.reverse_inj.mp eq)
  apply Equiv.ext
  intro a
  have h := congrFun ff (f a)
  simp only [Equiv.symm_apply_apply] at h
  simpa using (congrArg g h).symm

theorem list_as_order (l : List A) (nd : l.Nodup) (all : ∀ a : A, a ∈ l) :
    ∃ e : A ≃ Fin (Fintype.card A), List.ofFn (fun i => e.symm i)=l := by
  have full : l.toFinset=univ := by ext a; simp [all]
  have length : l.length=Fintype.card A := by rw [←List.toFinset_card_of_nodup nd,full,card_univ]
  let f : Fin l.length ≃ A := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.1 nd,fun a => List.mem_iff_get.mp (all a)⟩
  let g := (finCongr length.symm).trans f
  refine ⟨g.symm,?_⟩
  exact (List.ofFn_congr length l.get).symm.trans (List.ofFn_get l)

def orderWordsEquiv (irr : ∀ a, ¬D a a) : Order D ≃ ↥(words D univ) := by
  let encode : Order D → ↥(words D univ) := fun p =>
    ⟨reverseWord p.val,(reverse_word_iff D irr p.val).2 p.property⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · intro p q eq
    exact Subtype.ext (reverse_word_injective (congrArg Subtype.val eq))
  · intro w
    obtain ⟨nd,contains,_⟩ := mem_words.mp w.property
    obtain ⟨e,he⟩ := list_as_order w.val.reverse (List.nodup_reverse.mpr nd)
      (fun a => List.mem_reverse.mpr ((contains a).2 (mem_univ a)))
    have code : reverseWord e=w.val := by simp [reverseWord,he]
    have prop := (reverse_word_iff D irr e).1 (code ▸ w.property)
    exact ⟨⟨e,prop⟩,Subtype.ext code⟩

theorem order_words_card (irr : ∀ a, ¬D a a) : Nat.card (Order D)=(words D univ).card := by
  rw [Nat.card_congr (orderWordsEquiv D irr),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem ranking_count_words (G : Diagram D) : Nat.card (VertexRanking G)=(words D univ).card := by
  rw [ranking_count,order_words_card D (fun a h => (G.rises h).false)]

end BinaryRealization
