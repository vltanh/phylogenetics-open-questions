module

public import BlockCover.TwoValues

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

inductive Turn where
  | a | b | ha | hb
  deriving DecidableEq

open Turn
def Serves (c : Bool) (x y z : ℕ) (T : Network) : Turn → Prop
  | a => x ∈ T.leaves
  | b => y ∈ T.leaves
  | ha => z ∈ T.leaves ∧ y ∉ T.leaves
  | hb => z ∈ T.leaves ∧ x ∉ T.leaves ∧ (c = true → y ∉ T.leaves)

instance servDec (c : Bool) (x y z : ℕ) (T : Network) (d : Turn) :
    Decidable (Serves c x y z T d) := by cases d <;> unfold Serves <;> infer_instance

def Occupied (B T : Network) (x y z : ℕ) :=
  B.TreeDisplay T ∧ x ∈ T.leaves ∧ y ∈ T.leaves ∧ z ∈ T.leaves

structure Table (B : Network) (x y z : ℕ) (c : Bool) : Prop where
  binary : B.Binary
  ne : x ≠ y ∧ x ≠ z ∧ y ≠ z
  labels : B.leaves = {x,y,z}
  universal : Universal B
  pick (d : Turn) : ∃ S, MinimalReduction B S ∧ ∀ T, B.TreeDisplay T →
    Serves c x y z T d → Reduced B T S true
  mixed : ∃ T, Occupied B T x y z ∧
    ∀ S, MinimalReduction B S → Reduced B T S true → c = true → wins B S ≠ z
  bottom : c = true → ∃ T, B.TreeDisplay T ∧ y ∈ T.leaves ∧ z ∈ T.leaves ∧
    ∀ S, MinimalReduction B S → Reduced B T S true → wins B S = y
  separate : c = false → ∃ U V, B.TreeDisplay U ∧ B.TreeDisplay V ∧
    x ∈ U.leaves ∧ z ∈ U.leaves ∧ y ∈ V.leaves ∧ z ∈ V.leaves ∧
    ∀ S, MinimalReduction B S → Reduced B U S true → ¬Reduced B V S true
  avoid : ∀ S, MinimalReduction B S → wins B S = z →
    ∃ T, Occupied B T x y z ∧ ¬Reduced B T S true

variable {B T U : Network} {x y z : ℕ} {c : Bool}

lemma Occupied.rename (d : Occupied B T x y z) (h : B.Binary) (σ : Perm) :
    Occupied (B.ren σ) (T.ren σ) (σ x) (σ y) (σ z) :=
  ⟨d.1.rename h σ,(ren_leaf σ).mpr d.2.1,(ren_leaf σ).mpr d.2.2.1,(ren_leaf σ).mpr d.2.2.2⟩

lemma Table.rename (d : Table B x y z c) (σ : Perm) :
    Table (B.ren σ) (σ x) (σ y) (σ z) c := by
  have h := d.binary
  refine ⟨h.ren _,⟨σ.injective.ne d.ne.1,σ.injective.ne d.ne.2.1,σ.injective.ne d.ne.2.2⟩,
    by simp [ren_leaves,d.labels],d.universal.rename h σ,?_,?_,?_,?_,?_⟩
  · intro k
    obtain ⟨S,m,u⟩ := d.pick k
    refine ⟨_,m.rename h σ,?_⟩
    intro T t f
    obtain ⟨M,q,rfl⟩ := t.pull h
    exact (reduced_ren h (q.binary h) σ S true).mpr
      (u _ q (by cases k <;> simpa only [Serves,ren_leaf] using f))
  · obtain ⟨M,m,f⟩ := d.mixed
    refine ⟨_,m.rename h σ,?_⟩
    intro S s r a
    obtain ⟨O,k,rfl⟩ := s.pull h
    rw [wins_ren h]
    exact σ.injective.ne (f _ k ((reduced_ren h (m.1.binary h) σ O true).mp r) a)
  · intro e
    obtain ⟨M,m,i,j,f⟩ := d.bottom e
    refine ⟨_,m.rename h σ,(ren_leaf σ).mpr i,(ren_leaf σ).mpr j,?_⟩
    intro S s r
    obtain ⟨O,k,rfl⟩ := s.pull h
    rw [wins_ren h,f _ k ((reduced_ren h (m.binary h) σ O true).mp r)]
  · intro e
    obtain ⟨U,V,i,j,l,k,g,t,q⟩ := d.separate e
    refine ⟨_,_,i.rename h σ,j.rename h σ,(ren_leaf σ).mpr l,(ren_leaf σ).mpr k,
      (ren_leaf σ).mpr g,(ren_leaf σ).mpr t,?_⟩
    intro S s r u
    obtain ⟨O,m,rfl⟩ := s.pull h
    exact q _ m ((reduced_ren h (i.binary h) _ _ _).mp r) ((reduced_ren h (j.binary h) _ _ _).mp u)
  intro S s w
  obtain ⟨O,k,rfl⟩ := s.pull h
  rw [wins_ren h,σ.injective.eq_iff] at w
  obtain ⟨M,m,i⟩ := d.avoid _ k w
  exact ⟨_,m.rename h σ,fun z => i ((reduced_ren h (m.1.binary h) σ O true).mp z)⟩

def localRow (c : Bool) : Turn → List Pair
  | a => if c then [(6,5),(5,4),(6,4)] else [(6,4),(6,5),(5,4)]
  | b => if c then [(6,5),(4,5),(6,5)] else [(6,4),(6,5),(4,5)]
  | ha => if c then [(6,5),(5,4),(4,6)] else [(6,5),(4,6),(5,6)]
  | hb => if c then [(6,5),(5,4),(4,6)] else [(6,4),(5,6),(4,6)]

def leftTree : Network := ⟨0,{(0,1),(0,5),(1,6),(1,4)}⟩
def rightTree : Network := ⟨0,{(0,4),(0,2),(2,6),(2,5)}⟩
def armTree : Network := ⟨1,{(1,4),(1,2),(2,6),(2,5)}⟩

lemma reads (h : B.Binary) (p : B.live (localRow c a))
    (t : tcCheck (localRow c a)) (s : ∀ M ∈ B.localTrees, B.serves M (localRow c a) false)
    (f : ∀ d : Turn, B.live (localRow c d) ∧ ∀ M ∈ B.localTrees,
      Serves c 4 5 6 M d → B.serves M (localRow c d) true) :
    Universal B ∧ ∀ d : Turn, ∃ S, MinimalReduction B S ∧ ∀ M, B.TreeDisplay M →
      Serves c 4 5 6 M d → Reduced B M S true := by
  refine ⟨universal_check h p t s,?_⟩
  intro d
  refine ⟨_,(live_iff h).mp (f d).1,?_⟩
  intro M m g
  exact (serves_iff h (m.binary h) _ _).mp ((f d).2 M ((localTrees_iff h).mpr m) g)

set_option maxHeartbeats 1400000 in
lemma D_table : Table D 4 5 6 false := by
  obtain ⟨u,p⟩ := reads (c := false) D_binary (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by intro d;cases d <;> decide +kernel)
  have l : Occupied D leftTree 4 5 6 := ⟨instance_of_check D_binary (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  have r : Occupied D rightTree 4 5 6 := ⟨instance_of_check D_binary (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine ⟨D_binary,by decide,D_labels,u,p,⟨_,l,by simp⟩,by simp,?_,?_⟩
  · intro _
    have i := instance_of_check (M := fork 1 4 6) D_binary (by decide +kernel)
    have j := instance_of_check (M := fork 2 5 6) D_binary (by decide +kernel)
    refine ⟨_,_,i,j,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    have no : ∀ S ∈ D.game, D.serves (fork 1 4 6) S true → ¬D.serves (fork 2 5 6) S true :=
      by decide +kernel
    intro S m q w
    exact no _ ((game_iff D_binary).mpr m) ((serves_iff D_binary (i.binary D_binary) _ _).mpr q)
      ((serves_iff D_binary (j.binary D_binary) _ _).mpr w)
  have miss : ∀ S ∈ D.game, (D.run S).root = 6 →
      ¬D.serves leftTree S true ∨ ¬D.serves rightTree S true := by decide +kernel
  intro S s k
  rw [wins,← run_eq D_binary] at k
  rcases miss _ ((game_iff D_binary).mpr s) k with e|e
  · exact ⟨_,l,mt (serves_iff D_binary (l.1.binary D_binary) _ _).mpr e⟩
  exact ⟨_,r,mt (serves_iff D_binary (r.1.binary D_binary) _ _).mpr e⟩

set_option maxHeartbeats 1400000 in
lemma J_table : Table J 4 5 6 true := by
  obtain ⟨u,p⟩ := reads (c := true) J_binary (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by intro d;cases d <;> decide +kernel)
  have l : Occupied J armTree 4 5 6 := ⟨instance_of_check J_binary (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  have miss (S) (s : MinimalReduction J S) (r : Reduced J armTree S true) :
      wins J S ≠ 6 := by
    have a : ∀ S ∈ J.game, J.serves armTree S true → (J.run S).root ≠ 6 := by decide +kernel
    rw [wins,← run_eq J_binary]
    exact a _ ((game_iff J_binary).mpr s) ((serves_iff J_binary (l.1.binary J_binary) _ _).mpr r)
  refine ⟨J_binary,by decide,J_labels,u,p,⟨_,l,fun S s r _ => miss S s r⟩,?_,by simp,
    fun S s k => ⟨_,l,fun r => miss S s r k⟩⟩
  intro _
  have t := instance_of_check (M := fork 2 5 6) J_binary (by decide +kernel)
  refine ⟨_,t,by decide +kernel,by decide +kernel,?_⟩
  intro S s r
  have a : ∀ S ∈ J.game, J.serves (fork 2 5 6) S true → (J.run S).root = 5 := by decide +kernel
  rw [wins,← run_eq J_binary]
  exact a _ ((game_iff J_binary).mpr s) ((serves_iff J_binary (t.binary J_binary) _ _).mpr r)

end
end BlockCover
