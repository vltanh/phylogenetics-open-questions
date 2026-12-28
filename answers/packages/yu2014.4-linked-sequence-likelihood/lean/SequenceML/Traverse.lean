module

public import SequenceML.Network
public import SequenceML.Root

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


/-- `lem:encode` Positive transformed lengths at most one give nonnegative times and the assigned variables. -/
theorem Proof.settings {v : ℕ} {P : Type} (d : Design v P) (x : P → ℝ) (a : allowed d x) :
    Encoded d (parameters d x) x ∧ (∀ i p, 0 ≤ (parameters d x).duration i p) ∧
      ∀ i, (parameters d x).gamma i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨⟨?_,fun _ => rfl⟩,?_,a.2⟩
  · intro i p
    have k : ((d.clock i p).D:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (d.clock i p).pos
    change _ = Real.exp (-(-((d.clock i p).D:ℝ) * Real.log (x (d.length i p))) / (d.clock i p).D)
    rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ k,Real.exp_log (a.1 i p).1]
  intro i p
  exact mul_nonneg_of_nonpos_of_nonpos (by exact neg_nonpos.mpr (Nat.cast_nonneg _))
    (Real.log_nonpos (a.1 i p).1.le (a.1 i p).2)

/-- `lem:route` Independent parental choices for arriving lineages preserve the trace expansion. -/
theorem Proof.route_transfer {n s : ℕ} {P : Type} (x : P → ℝ) (g : P)
    (V : Forest n → Forest n → Trace n → ℝ)
    (B : Alignment n s → Forest n → Forest n → Poly P)
    (h : ∀ L M, Represents x (V L M) (fun r => B r L M)) (F L M : Forest n) :
    Represents x (fun tr => route (x g) (fun A C => V A C tr) F L M)
      (fun r => route (MvPolynomial.X g) (B r) F L M) := by
  induction F generalizing L M with
  | nil => exact h L M
  | cons b F ih =>
    intro tr
    simp only [Represents] at ih
    simp only [route]
    rw [ih (b::L) M tr,ih L (b::M) tr]
    simp only [map_add,map_sub,map_mul,map_one,evaluate_X,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

/-- `lem:send` One population edge maps a continuation to a polynomial in its length variable. -/
theorem Proof.send_transfer {v n s : ℕ} {P : Type} (d : Design v P) (w : Settings v) (x : P → ℝ)
    (e : Encoded d w x) (i : Fin v) (p : Vertex v) (V : Law n v) (B : Table n s v P)
    (h : ∀ H, Represents x (V H) (fun r => B r H)) (F : Forest n) (H : State n v) :
    Represents x (send d w i p V F H) (fun r => sendPoly d i p B F r H) := by
  intro tr
  simp only [sendPoly,value_through,e.1]
  exact Proof.edge_transfer _ x _ (fun r G => B r (push H p G))
    (fun G => h (push H p G)) _ _ _ _

/-- `lem:vertex` Backward traversal uses the same continuation for all arrivals in a parent population. -/
theorem Proof.vertex_transfer {v n s : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (i : Fin v)
    (V : Law n v) (B : Table n s v P)
    (h : ∀ H, Represents x (V H) (fun r => B r H)) (H : State n v) :
    Represents x (step N d w i V H) (fun r => stepPoly N d i B r H) := by
  intro tr
  simp only [step,stepPoly]
  cases N.parents i with
  | single p => exact Proof.send_transfer d w x e i p V B h _ _ _
  | pair p q =>
    rw [←e.2]
    exact Proof.route_transfer x (d.inherit i)
      (fun L M => send d w i p (send d w i q V M) L (clear H i))
      (fun r L M => sendPoly d i p (sendPoly d i q B M) L r (clear H i))
      (fun L M => Proof.send_transfer d w x e i p _ _
        (Proof.send_transfer d w x e i q _ _ h M) L _) _ _ _ tr

lemma fold_transfer (N : Network v) (d : Design v P) (w : Settings v) (x : P → ℝ)
    (e : Encoded d w x) (o : Alignment n s) (l : List (Fin v)) (H : State n v) :
    Represents x (l.foldr (step N d w) (finalLaw d.root o) H)
      (fun r => l.foldr (stepPoly N d) (finalPoly d.root o) r H) := by
  induction l generalizing H with
  | nil =>
    intro tr
    simp only [List.foldr_nil,finalPoly,finalLaw,evaluate_C]
    exact Proof.root_transfer _ _ _ _ _
  | cons i l ih =>
    exact Proof.vertex_transfer N d w x e i _ _ ih H

/-- `thm:locus` The network integral on a whole alignment equals a rational polynomial evaluated at encoded parameters. -/
theorem Proof.alignment_polynomial {v n s : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (atNode : Fin n → Vertex v)
    (o : Alignment n s) :
    likelihood N d w atNode o = evaluate x (polynomial N d atNode o) := by
  have h := fold_transfer N d w x e o (schedule v) (initial atNode) []
  simpa only [likelihood,polynomial,map_sum,moment,List.map_nil,List.prod_nil,mul_one] using h

/-- `thm:joint` The direct likelihood for independent loci is polynomial on transformed parameters. -/
theorem Proof.sequence_ml {v : ℕ} {P : Type} (N : Network v) (x : P → ℝ) (ls : List (Locus v P))
    (h : ∀ l ∈ ls, allowed l.design x) : joint N x ls = evaluate x (objective N ls) := by
  induction ls with
  | nil => simp [joint,objective]
  | cons l ls ih =>
    have k := (Proof.settings l.design x (h l (by simp))).1
    have t := ih (fun m u => h m (by simp [u]))
    simp only [joint,objective,List.map_cons,List.prod_cons,map_mul] at *
    rw [t,Locus.score,Locus.compile,Proof.alignment_polynomial _ _ _ _ k]

end
end SequenceML
