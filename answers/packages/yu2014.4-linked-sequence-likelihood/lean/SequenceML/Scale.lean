module

public import SequenceML.Size

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


def scale (a : Poly P) (m : Spectrum P) : Spectrum P :=
  m.map fun p => (p.1,a*p.2)

lemma scale_lift (a : Poly P) (D H : ℕ) (m : Spectrum P) :
    liftTerms D H (scale a m) = scale a (liftTerms D H m) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [scale,List.map_cons,liftTerms,List.flatMap_cons,List.cons_append,List.nil_append]
      at ih ⊢
    simp only [ih,mul_neg,mul_left_comm]

lemma scale_flat {ι : Type} (a : Poly P) (l : List ι) (f : ι → Spectrum P) :
    scale a (l.flatMap f) = l.flatMap (fun i => scale a (f i)) := by
  simp [scale,List.map_flatMap]

lemma scale_apply (a : Poly P) (m : Spectrum P) (i : P) :
    through (scale a m) i = a * through m i := by
  simp only [through,scale,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]

lemma hazard_mode (c : Clock) (F : Forest n) {r q : Alignment n s}
    (e : profile r = profile q) : hazard c r F = hazard c q F := by
  have h : degree r = degree q := funext fun b => congrArg (fun m : Mode n => m b) e
  simp [hazard,spent,h]

lemma root_mode (c : Clock) {r q : Alignment n s} (e : profile r = profile q) (k : ℕ)
    (F : Forest n) : rootFactor c r k F = rootFactor c q k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => simp only [rootFactor,hazard_mode _ _ e,ih]

lemma edge_mode (c : Clock) {r q : Alignment n s} (e : profile r = profile q) (a : Poly P)
    (A B : Forest n → Poly P) (h : ∀ F, A F = a * B F) (k : ℕ) (F : Forest n) :
    expandEdge c r A k F = scale a (expandEdge c q B k F) := by
  induction k generalizing F with
  | zero => simp [expandEdge,scale,h,hazard_mode _ _ e]
  | succ k ih =>
    have j (p : ℕ × Poly P) (m : Spectrum P) : scale a (p::m) = (p.1,a*p.2)::scale a m := rfl
    simp only [expandEdge,j,h,hazard_mode _ _ e,scale_flat,ih,scale_lift]

lemma route_scale (a g : Poly P) (A B : Forest n → Forest n → Poly P)
    (h : ∀ L M, A L M = a * B L M) (F L M : Forest n) :
    route g A F L M = a * route g B F L M := by
  induction F generalizing L M with
  | nil => exact h L M
  | cons b F ih => rw [route,route,ih,ih]; ring

lemma send_scale {r q : Alignment n s} (e : profile r = profile q) (d : Design v P)
    (i : Fin v) (p : Vertex v) (A B : Table n s v P) (a : Poly P)
    (h : ∀ H, A r H = a * B q H) (F : Forest n) (H : State n v) :
    sendPoly d i p A F r H = a * sendPoly d i p B F q H := by
  rw [sendPoly,sendPoly,edge_mode _ e a _ (fun G => B q (push H p G)) (fun _ => h _),
    scale_apply]

lemma step_scale {r q : Alignment n s} (e : profile r = profile q) (N : Network v)
    (d : Design v P) (i : Fin v) (A B : Table n s v P) (a : Poly P)
    (h : ∀ H, A r H = a * B q H) (H : State n v) :
    stepPoly N d i A r H = a * stepPoly N d i B q H := by
  simp only [stepPoly]
  cases N.parents i with
  | single p => exact send_scale e d i p A B a h _ _
  | pair p p' =>
    exact route_scale a (MvPolynomial.X (d.inherit i)) _ _
      (fun L M => send_scale e d i p _ _ a (send_scale e d i p' A B a h M) L _) _ _ _

lemma fold_scale {r q : Alignment n s} (e : profile r = profile q) (N : Network v)
    (d : Design v P) (o : Alignment n s) (l : List (Fin v)) (H : State n v) :
    l.foldr (stepPoly N d) (finalPoly d.root o) r H =
      MvPolynomial.C (linearWeight o r) * l.foldr (stepPoly N d) (unitTable d) q H := by
  induction l generalizing H with
  | nil => simp only [List.foldr_nil,finalPoly,unitTable,map_mul,root_mode _ e]
  | cons i l ih => exact step_scale e N d i _ _ _ ih H

/-- `lem:response` The unit response depends only on the profile of the strand frequencies. -/
theorem Proof.mode_response {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (r q : Alignment n s) (e : profile r = profile q) :
    response N d atNode r = response N d atNode q := by
  have h (l : List (Fin v)) (H : State n v) :
      l.foldr (stepPoly N d) (unitTable d) r H =
        1 * l.foldr (stepPoly N d) (unitTable d) q H := by
    induction l generalizing H with
    | nil => simp only [List.foldr_nil,unitTable,one_mul,root_mode _ e]
    | cons i l ih => exact step_scale e N d i _ _ _ ih H
  exact (h _ _).trans (one_mul _)

end
end SequenceML
