module
public import SplitDiversity.Component
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset

variable {α : Type} [DecidableEq α] {A B U : Finset α}
    {R : Finset (Finset α)} {E : Finset (α × α)}

def shift (A B U : Finset α) := (A \ U) ∪ (B ∩ U)

theorem shift_union (A B U : Finset α) : shift A B U ∪ shift B A U = A ∪ B := by
  ext; simp only [shift,mem_union,mem_inter,mem_sdiff];tauto

theorem shift_inter (A B U : Finset α) : shift A B U ∩ shift B A U = A ∩ B := by
  ext; simp only [shift,mem_union,mem_inter,mem_sdiff];tauto

theorem shift_card (A B U : Finset α) :
    (shift A B U).card + (A ∩ U).card = A.card + (B ∩ U).card := by
  have z : Disjoint (A \ U) (B ∩ U) := disjoint_left.mpr fun x m n =>
    (mem_sdiff.mp m).2 (mem_inter.mp n).2
  have p : (A ∩ U).card ≤ A.card := card_le_card inter_subset_left
  rw [shift,card_union_of_disjoint z,card_sdiff,inter_comm U A]
  omega

theorem transfer [Fintype α] (w : Weak univ R) (lt : B.card < A.card) :
    ∃ U, (shift A B U).card + 1 = A.card ∧ (shift B A U).card = B.card + 1 ∧
      ∀ S ∈ R, (A ∩ S).Nonempty → (B ∩ S).Nonempty →
        (shift A B U ∩ S).Nonempty ∧ (shift B A U ∩ S).Nonempty := by
  have k : (B \ A).card < (A \ B).card := by
    rw [card_sdiff,card_sdiff,inter_comm B A]
    have : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega
  obtain ⟨E,sub,m,cap⟩ := thin w (A \ B) (B \ A)
  have dis : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  obtain ⟨U,u,c,g⟩ := balanced_piece sub dis k cap
  have ix : (A \ B) ∩ U = A ∩ U := by
    ext x
    have z : x ∈ U → x ∈ (A \ B) ∪ (B \ A) := fun h => u h
    simp only [mem_sdiff,mem_inter,mem_union] at *
    tauto
  have iy : (B \ A) ∩ U = B ∩ U := by
    ext x
    have z : x ∈ U → x ∈ (A \ B) ∪ (B \ A) := fun h => u h
    simp only [mem_sdiff,mem_inter,mem_union] at *
    tauto
  rw [ix,iy] at g
  have := shift_card A B U
  have := shift_card B A U
  refine ⟨U,by omega,by omega,?_⟩
  rintro S h ⟨x,l⟩ ⟨y,r⟩
  obtain ⟨a,b⟩ := mem_inter.mp l
  obtain ⟨v,t⟩ := mem_inter.mp r
  have both (p) (i : p ∈ A) (j : p ∈ B) (n : p ∈ S) :
      (shift A B U ∩ S).Nonempty ∧ (shift B A U ∩ S).Nonempty := by
    have a : p ∈ shift A B U ∩ shift B A U := by rw [shift_inter];exact mem_inter.mpr ⟨i,j⟩
    exact ⟨⟨p,mem_inter.mpr ⟨(mem_inter.mp a).1,n⟩⟩,p,mem_inter.mpr ⟨(mem_inter.mp a).2,n⟩⟩
  by_cases e : x ∈ B
  · exact both x a e b
  by_cases f : y ∈ A
  · exact both y f v t
  obtain ⟨p,hp,s1,s2⟩ := m S h ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,e⟩,b⟩⟩
    ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨v,f⟩,t⟩⟩
  obtain ⟨j,l⟩ := mem_product.mp (sub hp)
  have x1 := (mem_sdiff.mp j).1
  have y1 := (mem_sdiff.mp l).1
  by_cases q : p.1 ∈ U
  · have p2 := (c p hp).mp q
    exact ⟨⟨p.2,by simp [shift,y1,p2,s2]⟩,p.1,by simp [shift,x1,q,s1]⟩
  have p2 := mt (c p hp).mpr q
  exact ⟨⟨p.1,by simp [shift,x1,q,s1]⟩,p.2,by simp [shift,y1,p2,s2]⟩

variable [Fintype α]

def allSides (R : Finset (Finset α)) := R ∪ R.image fun S => univ \ S

theorem full_weak (w : Weak univ R) : Weak univ (allSides R) := by
  by_contra h
  obtain ⟨a,m,b,n,c,j,d,l,p,q,r⟩ := triple_of_failure h
  have red (a b c d) (t : Separates (allSides R) a b c d) : Separates R a b c d := by
    obtain ⟨S,u,k⟩ := t
    rcases mem_union.mp u with s|s
    · exact ⟨S,s,k⟩
    obtain ⟨T,g,rfl⟩ := mem_image.mp s
    simp only [mem_sdiff,mem_univ,true_and,not_not] at k
    exact ⟨T,g,k.symm⟩
  exact forbidden w m n j l (red _ _ _ _ p) (red _ _ _ _ q) (red _ _ _ _ r)

end SplitDiversity
