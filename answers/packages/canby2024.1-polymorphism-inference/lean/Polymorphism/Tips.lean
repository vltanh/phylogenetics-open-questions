module
public import Polymorphism.Cut
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C k : ℕ}

def whole (B : ℕ) : Window B 0 := ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩

def onward (h : k ≤ B) : Window B k :=
  ⟨0,k,h,by simp⟩

def leftArm (h : k ≤ B) : Window B k :=
  ⟨1,0,Nat.zero_le _,by simpa using h⟩

def rightArm (h : k ≤ B) : Window B k :=
  ⟨2,0,Nat.zero_le _,by simp; omega⟩

def before (A : Finset (Label B)) (k : ℕ) := ∀ z ∈ A, z.val ≤ k

lemma syncRoot (B C : ℕ) : sync (whole B) (whole C) (root B) (root C) := by
  right
  refine ⟨_,_,_,_,rfl,rfl,?_,?_,rfl,?_⟩ <;>
    simp [valid,usable,whole,nameAt,boundary]

lemma syncSplit (A : Finset (Label B)) (n : Fin (B+1)) (D : Finset (Label C))
    (d : Fin (C+1)) (link : sync (whole B) (whole C) (.inl (A,n)) (.inl (D,d))) :
    n.val = d.val ∧ before A n.val ∧ before D n.val ∧ A.image Fin.val = D.image Fin.val := by
  rcases link with bad|⟨A',n',D',d',e,e',h,g,count,eq⟩
  · cases bad
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj e)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj e')
  simp only [whole,Nat.sub_zero] at count
  have full : ∀ (b : ℕ), nameAt (whole b) = Fin.val := by
    intro b
    funext a
    simp [nameAt,whole,boundary]
  rw [full,full] at eq
  refine ⟨count,?_,?_,eq⟩
  · intro z hz
    have usableZ := h.2 _ hz
    simp only [usable,boundary,whole,Fin.val_zero,zero_mul,zero_add] at usableZ
    omega
  intro z hz
  have usableZ := g.2 _ hz
  simp only [usable,boundary,whole,Fin.val_zero,zero_mul,zero_add] at usableZ
  omega

lemma beginSync (w : Window B k) (v : Window C k) (A : Finset (Label B)) (n : Fin (B+1))
    (D : Finset (Label C)) (d : Fin (C+1)) (hn : n.val = w.start) (hd : d.val = v.start)
    (a : before A k) (b : before D k) (eq : A.image Fin.val = D.image Fin.val) :
    sync w v (.inl (A,n)) (.inl (D,d)) := by
  refine .inr ⟨A,n,D,d,rfl,rfl,⟨hn.ge,fun z m => .inl (a z m)⟩,
    ⟨hd.ge,fun z m => .inl (b z m)⟩,by omega,?_⟩
  have u : A.image (nameAt w) = A.image Fin.val :=
    image_congr (fun z m => by simp [nameAt,a z m])
  have t : D.image (nameAt v) = D.image Fin.val :=
    image_congr (fun z m => by simp [nameAt,b z m])
  exact u.trans (eq.trans t.symm)

lemma disjointNames (h : k ≤ B) (A D : Finset (Label B)) (n d : Fin (B+1))
    (a : valid (leftArm h) A n) (b : valid (rightArm h) D d) :
    (shared k A ∩ shared k D).card = (A ∩ D).card := by
  have eq : shared k A ∩ shared k D = (A ∩ D).image Fin.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,l⟩ := mem_inter.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp m
      obtain ⟨v,hv,eq⟩ := mem_image.mp l
      have : v = u := Fin.ext eq
      subst v
      exact mem_image_of_mem _ (mem_inter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hv).1⟩)
    intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨m,l⟩ := mem_inter.mp hu
    have au := a.2 u m
    have bu := b.2 u l
    simp [usable,boundary,leftArm,rightArm] at au bu
    have small : u.val ≤ k := by omega
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨m,small⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨l,small⟩)⟩
  rw [eq,card_image_of_injective _ Fin.val_injective]

lemma outcomeMask (kind : Similarity) (h : k ≤ B) (A D : Finset (Label B)) (n d : Fin (B+1))
    (a : valid (leftArm h) A n) (b : valid (rightArm h) D d) :
    outcome kind (.inl (A,n)) (.inl (D,d)) =
    masked kind k (.inl (A,n)) (.inl (D,d)) := by
  change score kind A D = byCount kind _ _ _
  rw [scoreCount,disjointNames h A D n d a b]

lemma maskMatch (kind : Similarity) (w w' : Window B k) (v v' : Window C k)
    (A D : Finset (Label B)) (n d : Fin (B+1))
    (X Y : Finset (Label C)) (i j : Fin (C+1))
    (a : sync w v (.inl (A,n)) (.inl (X,i))) (b : sync w' v' (.inl (D,d)) (.inl (Y,j))) :
    masked kind k (.inl (A,n)) (.inl (D,d)) =
    masked kind k (.inl (X,i)) (.inl (Y,j)) := by
  obtain ⟨e,f⟩ := syncCut _ _ _ _ _ _ a
  obtain ⟨g,l⟩ := syncCut _ _ _ _ _ _ b
  unfold masked
  rw [e,f,g,l]

end Polymorphism
