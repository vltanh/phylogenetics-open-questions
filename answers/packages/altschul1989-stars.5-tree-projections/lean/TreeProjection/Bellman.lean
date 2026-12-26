module
public import TreeProjection.Tables
public import TreeProjection.Retain
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {P Q : Problem V E} {pi : V → V} {B : ℝ} {ok : V → Prop}

theorem restriction (start : pi P.src = Q.src) (finish : pi P.dst = Q.dst)
    (sub : Q.edges ⊆ P.edges) (steps : ∀ x y a, P.arc x y a → Labels Q pi x y a) :
    Projection P Q pi := by
  refine ⟨start, finish, sub, fun x y a h => ?_⟩
  rcases steps x y a h with r | ⟨b, arc, eq⟩
  · exact Or.inl r
  exact Or.inr ⟨b, arc, le_of_eq (sum_congr rfl eq)⟩

private lemma ends {u v : V} {a : E → ℝ} (h : Route P ok u v a) : ok u ∧ ok v := by
  induction h with
  | nil _ hu => exact ⟨hu,hu⟩
  | cons hu _ _ ih => exact ⟨hu,ih.2⟩

theorem potentials (d r : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    {u v : V} {a : E → ℝ} (h : Route P ok u v a) :
    d v ≤ d u + cost P.edges a ∧ r u ≤ cost P.edges a + r v := by
  induction h with
  | nil => simp [cost]
  | @cons u v w a b hu arc tail ih =>
    have f := fw.step u v a hu (ends tail).1 arc
    have g := bw.step u v a hu (ends tail).1 arc
    have eq : cost P.edges (a+b) = cost P.edges a + cost P.edges b := by
      simp only [cost, Pi.add_apply, sum_add_distrib]
    rw [eq]
    constructor <;> linarith [ih.1, ih.2]

theorem bellman (d r f : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    (out : Outputs P ok B d r f) : Inside P ok B f := by
  constructor
  · rintro v _ ⟨b,c,p,q,rfl⟩ cap
    have eq : cost P.edges (b+c) = cost P.edges b + cost P.edges c := by
      simp only [cost, Pi.add_apply, sum_add_distrib]
    have h : d v + r v ≤ cost P.edges (b+c) := by
      linarith [(potentials d r fw bw p).1, (potentials d r fw bw q).2,
        fw.init (ends p).1, bw.init (ends q).2]
    exact (out.1 v (ends p).2 (h.trans cap)).trans h
  · intro v hv
    obtain ⟨b,c,p,q,e⟩ := out.2 v hv
    refine ⟨b+c, ⟨b,c,p,q,rfl⟩, ?_⟩
    simpa only [cost, Pi.add_apply, sum_add_distrib] using e

theorem exact_table (d r f : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    (out : Outputs P ok B d r f) (safe : Safe P B ok) : Correct P B f := by
  exact exact_inside safe f (bellman d r f fw bw out)

end TreeProjection
