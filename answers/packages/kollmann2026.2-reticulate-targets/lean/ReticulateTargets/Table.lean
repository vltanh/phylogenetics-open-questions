module

public import ReticulateTargets.Triple

set_option autoImplicit false
set_option maxHeartbeats 1500000

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y Z W U V K : Network} {x y z : ℕ} {S I J O L : List Pair}
    {m n l : ℕ}

inductive Kind where
  | regular | left | right
  deriving DecidableEq

inductive Turn where
  | plain | leftA | leftH | rightB | rightH

open Turn

def ServesEach (serve : Turn → Prop) (T : Network) (x y z : ℕ) :=
  (z ∉ T.leaves ∧ serve plain) ∨
  (z ∉ T.leaves ∧ x ∉ T.leaves ∧ serve rightB) ∨
  (x ∉ T.leaves ∧ y ∉ T.leaves ∧ serve leftH) ∨
  (y ∉ T.leaves ∧ serve leftA ∧ serve leftH) ∨
  (x ∉ T.leaves ∧ serve rightB ∧ serve rightH) ∨
  (y ∉ T.leaves ∧ serve leftA ∧ serve plain ∧ serve rightH) ∨
  (x ∉ T.leaves ∧ serve rightB ∧ serve leftH) ∨
  (serve plain ∧ ((serve leftA ∧ serve leftH) ∨ (serve rightB ∧ serve rightH)))

def Two (B T : Network) (x y : ℕ) := B.Display T ∧ x ∈ T.leaves ∧ y ∈ T.leaves
def Three (B T : Network) (x y z : ℕ) := Two B T x y ∧ z ∈ T.leaves

def Conflict (B T U : Network) : Prop :=
  ∀ S, MinimalReduction B S → Reduced B T S false → ¬Reduced B U S false

structure Table (B : Network) (x y z : ℕ) : Prop where
  binary : B.Binary
  ne : x ≠ y ∧ x ≠ z ∧ y ≠ z
  labels : B.leaves = {x,y,z}
  plan : ∃ f : Turn → List Pair, (∀ i, MinimalReduction B (f i)) ∧
    ∀ T, B.Display T →
      ServesEach (fun k => Reduced B T (f k) true) T x y z
  tests : ∃ A D R P Q, Two B A x z ∧ Two B D y z ∧ Two B R x y ∧
    Three B P x y z ∧ Three B Q x y z ∧
    Conflict B A D ∧ Conflict B R A ∧ Conflict B R D ∧ Conflict B P A ∧ Conflict B Q D

lemma Two.rename (d : Two B T x y) (b : B.Binary) (σ : Perm) :
    Two (B.ren σ) (T.ren σ) (σ x) (σ y) :=
  ⟨d.1.rename b σ,(ren_leaf σ).mpr d.2.1,(ren_leaf σ).mpr d.2.2⟩

lemma Three.rename (d : Three B T x y z) (b : B.Binary) (σ : Perm) :
    Three (B.ren σ) (T.ren σ) (σ x) (σ y) (σ z) :=
  ⟨d.1.rename b σ,(ren_leaf σ).mpr d.2⟩

lemma Conflict.rename (d : Conflict B T U) (b : B.Binary) (t : B.Display T) (u : B.Display U)
    (σ : Perm) : Conflict (B.ren σ) (T.ren σ) (U.ren σ) := by
  intro S m r q
  obtain ⟨O,o,rfl⟩ := m.pull b
  exact d O o ((reduced_ren b (t.binary b) σ O false).mp r)
    ((reduced_ren b (u.binary b) σ O false).mp q)

lemma Table.rename (d : Table B x y z) (σ : Perm) : Table (B.ren σ) (σ x) (σ y) (σ z) := by
  obtain ⟨a,b,c⟩ := d.ne
  have h := d.binary
  refine ⟨h.ren σ,⟨σ.injective.ne a,σ.injective.ne b,σ.injective.ne c⟩,
    by simp [ren_leaves,d.labels],?_,?_⟩
  · obtain ⟨f,m,p⟩ := d.plan
    refine ⟨fun i => (f i).map (act σ),fun i => (m i).rename h σ,?_⟩
    intro T t
    obtain ⟨U,u,rfl⟩ := t.pull h
    simpa only [ServesEach,ren_leaf,reduced_ren h (u.binary h)] using p _ u
  obtain ⟨A,D,R,P,Q,a,d,r,p,q,w,u,v,t,k⟩ := d.tests
  exact ⟨_,_,_,_,_,a.rename h σ,d.rename h σ,r.rename h σ,p.rename h σ,q.rename h σ,
    w.rename h a.1 d.1 σ,u.rename h r.1 a.1 σ,v.rename h r.1 d.1 σ,
    t.rename h p.1.1 a.1 σ,k.rename h q.1.1 d.1 σ⟩

lemma conflict_check (h : B.Binary) (a : B.Display T) (b : B.Display U)
    (e : ∀ S ∈ B.game, B.serves T S false → ¬B.serves U S false) : Conflict B T U := by
  exact fun S m r t => e S ((game_iff h).mpr m)
    ((serves_iff h (a.binary h) _ _).mpr r) ((serves_iff h (b.binary h) _ _).mpr t)

def rightTri := triangle 0 2 3 5 6
def sidePair := fork 0 4 5
def leftTree : Network := ⟨0,{(0,1),(0,5),(1,6),(1,4)}⟩
def rightTree : Network := ⟨0,{(0,4),(0,2),(2,6),(2,5)}⟩

def rowD : Turn → List Pair
  | plain => [(6,4),(6,5),(5,4)]
  | leftA => [(6,4),(5,6),(6,4)]
  | leftH => [(6,4),(5,6),(4,6)]
  | rightB => [(6,5),(4,6),(6,5)]
  | rightH => [(6,5),(4,6),(5,6)]

lemma D_plan : ∀ T, D.Display T →
    ServesEach (fun k => Reduced D T (rowD k) true) T 4 5 6 := by
  have check : ∀ T ∈ D.instances,
      (6 ∉ T.leaves ∧ D.serves T (rowD plain) true) ∨
      (6 ∉ T.leaves ∧ 4 ∉ T.leaves ∧ D.serves T (rowD rightB) true) ∨
      (4 ∉ T.leaves ∧ 5 ∉ T.leaves ∧ D.serves T (rowD leftH) true) ∨
      (5 ∉ T.leaves ∧ D.serves T (rowD leftA) true ∧ D.serves T (rowD leftH) true) ∨
      (4 ∉ T.leaves ∧ D.serves T (rowD rightB) true ∧ D.serves T (rowD rightH) true) ∨
      (5 ∉ T.leaves ∧ D.serves T (rowD leftA) true ∧ D.serves T (rowD plain) true ∧ D.serves T (rowD rightH) true) ∨
      (4 ∉ T.leaves ∧ D.serves T (rowD rightB) true ∧ D.serves T (rowD leftH) true) ∨
      (D.serves T (rowD plain) true ∧ ((D.serves T (rowD leftA) true ∧ D.serves T (rowD leftH) true) ∨ (D.serves T (rowD rightB) true ∧ D.serves T (rowD rightH) true))) := by decide +kernel
  intro T t
  simpa only [ServesEach,serves_iff D_binary (t.binary D_binary)] using
    check _ ((instances_iff D_binary).mpr t)

lemma D_table : Table D 4 5 6 := by
  refine ⟨D_binary,by decide,D_labels,⟨rowD,?_,D_plan⟩,?_⟩
  · intro i
    apply (live_iff D_binary).mp
    cases i <;> decide +kernel
  have a := instance_of_check (M := leftTri) D_binary (by decide +kernel)
  have b := instance_of_check (M := rightTri) D_binary (by decide +kernel)
  have r := instance_of_check (M := sidePair) D_binary (by decide +kernel)
  have p := instance_of_check (M := leftTree) D_binary (by decide +kernel)
  have q := instance_of_check (M := rightTree) D_binary (by decide +kernel)
  refine ⟨_,_,_,_,_,⟨a,?_,?_⟩,⟨b,?_,?_⟩,⟨r,?_,?_⟩,⟨⟨p,?_,?_⟩,?_⟩,⟨⟨q,?_,?_⟩,?_⟩,
    conflict_check D_binary a b ?_,conflict_check D_binary r a ?_,
    conflict_check D_binary r b ?_,conflict_check D_binary p a ?_,conflict_check D_binary q b ?_⟩
  all_goals decide +kernel

end
end ReticulateTargets
