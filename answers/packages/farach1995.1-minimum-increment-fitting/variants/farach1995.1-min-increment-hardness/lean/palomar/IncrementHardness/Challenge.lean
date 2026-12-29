import IncrementHardness.Defs
namespace IncrementHardness.Palomar
open IncrementHardness
universe u v w

theorem clipped_complete {X : Type*} (D T : X → X → ℝ) (e : ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (h : Centered D T e) :
    Increment (clip D e) T (2*e) := by
  sorry

theorem encoded_gap {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C)
    (L : Tag V C → Tag V C → ℝ) (E : Encoding I.clause L)
    (δ : ℝ) (hδ : δ < 1/4)
    (H : Increment L (fun a b => G.d (point G I a) (point G I b)) (4+δ)) :
    Satisfiable I.clause := by
  sorry

end IncrementHardness.Palomar
