module

public import BlockCover.Paired

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y Z : Network} {x y z m n l : ℕ} {p q r : Prop}

structure Faces (B : Network) (x y z : ℕ) : Prop where
  test : ∃ T : Bool → Network, (∀ u, Occupied B (T u) x y z) ∧
    ∀ S, MinimalReduction B S → wins B S = z → Reduced B (T false) S true →
      ¬Reduced B (T true) S true
  cover : ∃ h : Bool → List Pair, (∀ i, MinimalReduction B (h i) ∧ wins B (h i) = z) ∧
    ∀ T, B.TreeDisplay T → z ∈ T.leaves → ∃ i, Reduced B T (h i) true

lemma Faces.rename (f : Faces B x y z) (h : B.Binary) (σ : Perm) :
    Faces (B.ren σ) (σ x) (σ y) (σ z) := by
  obtain ⟨T,t,u⟩ := f.test
  obtain ⟨k,q,d⟩ := f.cover
  refine ⟨⟨fun i => (T i).ren σ,fun i => (t i).rename h σ,?_⟩,
    ⟨fun i => (k i).map (act σ),fun i => ⟨(q i).1.rename h σ,by rw [wins_ren h,(q i).2]⟩,?_⟩⟩
  · intro S m e a b
    obtain ⟨O,g,rfl⟩ := m.pull h
    rw [wins_ren h,σ.injective.eq_iff] at e
    exact u _ g e ((reduced_ren h ((t false).1.binary h) _ _ _).mp a)
      ((reduced_ren h ((t true).1.binary h) _ _ _).mp b)
  intro M m e
  obtain ⟨N,g,rfl⟩ := m.pull h
  obtain ⟨i,q⟩ := d N g ((ren_leaf _).mp e)
  exact ⟨i,(reduced_ren h (g.binary h) _ _ _).mpr q⟩

set_option maxHeartbeats 1200000 in
lemma D_faces : Faces D 4 5 6 := by
  let T (b : Bool) := if b then rightTree else leftTree
  let f (b : Bool) := localRow false (if b then .hb else .ha)
  have q (b) : Occupied D (T b) 4 5 6 := by
    cases b <;> exact ⟨instance_of_check D_binary (by decide +kernel),
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine ⟨⟨T,q,?_⟩,⟨f,?_,?_⟩⟩
  · have miss : ∀ S ∈ D.game, (D.run S).root = 6 →
        D.serves leftTree S true → ¬D.serves rightTree S true := by decide +kernel
    intro S s k u v
    rw [wins,← run_eq D_binary] at k
    exact miss _ ((game_iff D_binary).mpr s) k
      ((serves_iff D_binary ((q false).1.binary D_binary) _ _).mpr u)
      ((serves_iff D_binary ((q true).1.binary D_binary) _ _).mpr v)
  · intro i
    rw [← live_iff D_binary,wins,← run_eq D_binary]
    cases i <;> decide +kernel
  have all : ∀ M ∈ D.localTrees, 6 ∈ M.leaves → ∃ i, D.serves M (f i) true :=
    by decide +kernel
  intro M m e
  obtain ⟨i,r⟩ := all _ ((localTrees_iff D_binary).mpr m) e
  exact ⟨i,(serves_iff D_binary (m.binary D_binary) _ _).mp r⟩

lemma witness (h : Exact X m p) (u : p) :
    ∃ (T : Fin m → Network) (slot : Row X → Fin m), (∀ i, X.TreeDisplay (T i)) ∧
    ∀ w i, Reduced X (T i) w.val true → slot w = i := by
  obtain ⟨f,k,d⟩ := h.lower.sep u
  choose t a b using fun i => (show ∃ T, X.TreeDisplay T ∧
    f i = fun w => Reduced X T w.val true from k i)
  have e (w : Row X) : ∃ i, ∀ j, Reduced X (t j) w.val true → i = j := by
    by_cases m : ∃ i, f i w
    · obtain ⟨i,q⟩ := m
      exact ⟨i,fun j r => d w _ _ q (by rw [b];exact r)⟩
    exact ⟨⟨0,h.pos⟩,fun j r => (m ⟨j,by rw [b];exact r⟩).elim⟩
  choose g o using e
  exact ⟨t,g,a,o⟩

end Layers
end
end BlockCover
