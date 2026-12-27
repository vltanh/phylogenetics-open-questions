module
public import SplitDiversity.Exact
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {α : Type} [DecidableEq α] {X Q A : Finset α} {R : Finset (Finset α)}
  {a b c d : α}

def Separates (R : Finset (Finset α)) (a b c d : α) :=
  ∃ A ∈ R, (a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ c ∈ A ∧ d ∈ A)

def groupCut (Q : Finset α) (a b : α) : Finset (Finset α) :=
  {{a,b},Q \ {a,b}}

def cuts (R : Finset (Finset α)) (Q : Finset α) :=
  (R.filter fun A => (Q ∩ A).card = 2).image (FourCut Q)

theorem cut_inj (Q : Finset α) (a : α) : Function.Injective (groupCut Q a) := by
  intro b c eq
  have p : ({a,b} : Finset α) ∈ groupCut Q a c := eq ▸ (show ({a,b} : Finset α) ∈ groupCut Q a b by
    simp [groupCut])
  have m : ({a,c} : Finset α) ∈ groupCut Q a b := eq.symm ▸
    (show ({a,c} : Finset α) ∈ groupCut Q a c by simp [groupCut])
  have same (x y) (e : ({a,x} : Finset α) ∈ groupCut Q a y) : x = a ∨ x = y := by
    rcases mem_insert.mp e with p|p
    · have b : x ∈ ({a,y} : Finset α) := p ▸ (show x ∈ ({a,x} : Finset α) by simp)
      simpa using b
    have k := mem_singleton.mp p
    have b : a ∈ Q \ ({a,y} : Finset α) := k ▸ (show a ∈ ({a,x} : Finset α) by simp)
    simp at b
  have := same _ _ m
  have := same _ _ p
  grind

theorem classify (size : Q.card = 4) (ma : a ∈ Q) :
    cuts R Q ⊆ (Q.erase a).image (groupCut Q a) := by
  intro g mg
  obtain ⟨A,h,rfl⟩ := mem_image.mp mg
  have c := (mem_filter.mp h).2
  let U := if a ∈ A then Q ∩ A else Q \ A
  have cu : U.card = 2 := by
    unfold U
    split
    · exact c
    rw [card_sdiff,inter_comm,c,size]
  have p : a ∈ U := by unfold U;split <;> simp [*]
  have z : U ⊆ Q := by unfold U;split;exact inter_subset_left;exact sdiff_subset
  obtain ⟨b,e⟩ := card_eq_one.mp (show (U.erase a).card = 1 by rw [card_erase_of_mem p,cu])
  have m : b ∈ U.erase a := by simp [e]
  obtain ⟨ne,mb⟩ := mem_erase.mp m
  have ab : ({a,b} : Finset α) = U := by rw [←e,insert_erase p]
  refine mem_image.mpr ⟨b,mem_erase.mpr ⟨ne,z mb⟩,?_⟩
  unfold groupCut FourCut
  rw [ab]
  unfold U
  split
  · have k : Q \ (Q ∩ A) = Q \ A := by ext;simp
    rw [k]
  rw [sdiff_sdiff_self_left,pair_comm]

theorem observes (eq : Q = {a,b,c,d}) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (f : c ≠ d) :
    groupCut Q a b ∈ cuts R Q ↔ Separates R a b c d := by
  have ma : a ∈ Q := by simp [eq]
  have mb : b ∈ Q := by simp [eq]
  have mc : c ∈ Q := by simp [eq]
  have md : d ∈ Q := by simp [eq]
  constructor
  · intro h
    obtain ⟨A,m,e⟩ := mem_image.mp h
    have g : ({a,b} : Finset α) ∈ FourCut Q A := by rw [e];simp [groupCut]
    have k (x) (p : x ∈ Q) (u : Q ∩ A = {a,b}) : x ∈ A ↔ x = a ∨ x = b := by
      rw [←show x ∈ Q ∩ A ↔ x ∈ A from by simp [p],u];simp
    have l (x) (p : x ∈ Q) (u : Q \ A = {a,b}) : x ∉ A ↔ x = a ∨ x = b := by
      rw [←show x ∈ Q \ A ↔ x ∉ A from by simp [p],u];simp
    refine ⟨A,(mem_filter.mp m).1,?_⟩
    rcases mem_insert.mp g with t|t
    · have u := k a ma t.symm
      have v := k b mb t.symm
      have w := k c mc t.symm
      have z := k d md t.symm
      grind
    have u := l a ma (mem_singleton.mp t).symm
    have v := l b mb (mem_singleton.mp t).symm
    have w := l c mc (mem_singleton.mp t).symm
    have z := l d md (mem_singleton.mp t).symm
    grind
  rintro ⟨A,m,h⟩
  have size (e : Q.card = 4) (f : Q \ A = {a,b}) : (Q ∩ A).card = 2 := by
    have g : (Q \ A).card = 2 := by rw [f,card_pair ab]
    rw [card_sdiff,inter_comm,e] at g;omega
  rcases h with ⟨x,y,z,w⟩|⟨x,y,z,w⟩
  · have u : Q ∩ A = {a,b} := by ext i;simp [eq];grind
    have v : Q \ {a,b} = Q \ A := by rw [←u];ext;simp
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨m,by rw [u,card_pair ab]⟩,
      by unfold FourCut groupCut;rw [u,v]⟩
  have u : Q \ A = {a,b} := by ext i;simp [eq];grind
  have v : Q \ {a,b} = Q ∩ A := by rw [←u,sdiff_sdiff_self_left]
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨m,size (card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,f,eq⟩) u⟩,
    by unfold FourCut groupCut;rw [u,v,pair_comm]⟩

end SplitDiversity
