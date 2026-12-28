module
public import DominantTaxa.Adaptive
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {f : ℕ → ℕ}

structure faithful (P : Table) (X : Nodes) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f (X : Set ℕ)
  cell : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P (f a) (f b) (f c) ↔ P a b c

theorem faithful.cut (h : faithful P X f) (u : Y ⊆ X) : faithful P Y f :=
  ⟨h.inj.mono u,fun _ i _ j _ k => h.cell _ (u i) _ (u j) _ (u k)⟩

theorem faithful.out (h : faithful P X f) (s : C ⊆ X) :
    X.image f \ C.image f = (X \ C).image f := by
  ext x
  constructor
  · intro i
    obtain ⟨a,j⟩ := mem_sdiff.mp i
    obtain ⟨b,k,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨k,fun u => j (mem_image_of_mem _ u)⟩,rfl⟩
  intro i
  obtain ⟨b,k,rfl⟩ := mem_image.mp i
  obtain ⟨a,j⟩ := mem_sdiff.mp k
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ a,?_⟩
  intro u
  obtain ⟨c,l,e⟩ := mem_image.mp u
  exact j (h.inj (s l) a e ▸ l)

theorem faithful.sn (h : faithful P X f) (t : SN P X C) :
    SN P (X.image f) (C.image f) := by
  refine ⟨t.1.image _,image_mono f t.2.1,?_⟩
  intro a i b j c l m
  rw [h.out t.2.1] at l
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  obtain ⟨y,v,rfl⟩ := mem_image.mp j
  obtain ⟨z,d,rfl⟩ := mem_image.mp l
  exact t.2.2 _ u _ v _ d ((h.cell _ (t.2.1 u) _ (mem_sdiff.mp d).1 _ (t.2.1 v)).mp m)

theorem faithful.rep (h : faithful P X f) (t : C ⊆ X) (p : Represents P X C c) :
    Represents P (X.image f) (C.image f) (f c) := by
  refine ⟨mem_image_of_mem _ p.1,?_⟩
  intro a i b j d l
  rw [h.out t] at j l
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  obtain ⟨y,v,rfl⟩ := mem_image.mp j
  obtain ⟨z,g,rfl⟩ := mem_image.mp l
  have vy := (mem_sdiff.mp v).1
  have vz := (mem_sdiff.mp g).1
  rw [h.cell _ (t u) _ vy _ vz,h.cell _ (t p.1) _ vy _ vz,
      h.cell _ vy _ vz _ (t u),h.cell _ vy _ vz _ (t p.1)]
  exact p.2 _ u _ v _ g

theorem Width.rename (p : Width P w X) (h : faithful P X f) : Width P w (X.image f) := by
  induction p with
  | leaf n => exact .leaf (card_image_le.trans n)
  | split s t _ _ l r =>
    refine .split (h.sn s) (h.rep s.2.1 t) (l (h.cut s.2.1)) ?_
    have y := r (h.cut (quotient_sub s.2.1 t.1))
    simpa only [quotientSet,image_insert,h.out s.2.1] using y

end DominantTaxa
