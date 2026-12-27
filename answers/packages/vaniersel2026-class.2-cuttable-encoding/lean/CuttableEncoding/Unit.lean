module

public import CuttableEncoding.Collision
public import CuttableEncoding.Protected
public import CuttableEncoding.Distinct
public import CuttableEncoding.Threshold

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

lemma carry_shortest {V W X Y : Type} {G : Graph V} {l : X ↪ V}
    (e : V ≃ W) (f : X ≃ Y) (a b : Y) {d : ℕ}
    (h : Shortest G.Adj (l (f.symm a)) (l (f.symm b)) d) :
    Shortest (push G e).Adj (encode e f l a) (encode e f l b) d := by
  obtain ⟨⟨w,hw,eq⟩,min⟩ := h
  constructor
  · exact ⟨_,carry_walk e _ _ w hw (fun x y => (push_adj G e x y).mp),by simp [eq]⟩
  intro p hp
  have h := carry_walk e.symm _ _ p hp (S := G.Adj) (fun _ _ h => h)
  simp [encode] at h
  simpa using min _ h

open Switch

theorem unit_distance_collision (q : ℕ) :
    ∃ (n m : ℕ) (G H : Graph (Fin n)) (labels : Fin m ↪ Fin n) (d : Fin m → Fin m → ℕ),
      4 ≤ m ∧ Binary G.Adj labels ∧ Binary H.Adj labels ∧
      Cuttable G.Adj q ∧ Cuttable H.Adj q ∧ ¬ SameCore G.Adj H.Adj labels labels ∧
      ∀ a b, Shortest G.Adj (labels a) (labels b) (d a b) ∧
        Shortest H.Adj (labels a) (labels b) (d a b) := by
  obtain ⟨h,p,hp⟩ := shortcut_exists q
  let F : Frame h q := ⟨p⟩
  let e := Fintype.equivFin (Vertex h q)
  let f := Fintype.equivFin (Taxa h q)
  let d := fun x y => (net F false).dist (labels h q (f.symm x)) (labels h q (f.symm y))
  refine ⟨_,_,push (grove F false) e,push (grove F true) e,encode e f (labels h q),
    d,?_,push_binary e f (binary F false),push_binary e f (binary F true),
    carry_cuttable e (fun _ _ => Iff.rfl) (cuttable F false q (by omega)),
    carry_cuttable e (fun _ _ => Iff.rfl) (cuttable F true q (by omega)),
    push_noniso e f (distinct F),fun a b => ?_⟩
  · let pick : Hub → Taxa h q := fun x => ((x,List.Vector.replicate _ false),0)
    have inj : Function.Injective pick := fun _ _ h => congrArg (fun t : Taxa _ _ => t.1.1) h
    exact (show 4 ≤ Fintype.card Hub by decide).trans (Fintype.card_le_of_injective _ inj)
  refine ⟨carry_shortest e f a b ?_,carry_shortest e f a b ?_⟩
  · exact (shortest_iff (G := net F false)).mpr
      ⟨reach_iff.mp (connected F false _ _),rfl⟩
  exact (shortest_iff (G := net F true)).mpr
    ⟨reach_iff.mp (connected F true _ _),(equal_metric F hp _ _).symm⟩

end CuttableEncodingProof
