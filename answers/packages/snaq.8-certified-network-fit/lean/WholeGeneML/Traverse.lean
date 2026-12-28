module

public import WholeGeneML.Network
public import WholeGeneML.Transfer

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n v : ℕ} {P : Type}

/-- `lem:physical` Positive branch coordinates on the unit cube encode nonnegative times and probabilities. -/
theorem Proof.physical {P : Type} {v : ℕ} (d : Design v P) (x : P → ℝ)
    (h : valid d x) : encoded d (parameters d x) x ∧
    (∀ i p, 0 ≤ (parameters d x).duration i p) ∧
    (∀ i, (parameters d x).gamma i ∈ Set.Icc (0:ℝ) 1) := by
  refine ⟨⟨fun i p => ?_,fun _ => rfl⟩,fun i p => ?_,fun i => h.1 _⟩
  · simp only [parameters,neg_neg,Real.exp_log (h.2 i p)]
  · exact neg_nonneg.mpr (Real.log_nonpos (h.2 i p).le (h.1 _).2)

/-- `lem:route` A draw gate for each entering lineage implements independent routing at a reticulation. -/
theorem Proof.route_value {P : Type} {n : ℕ} (x : P → ℝ) (i : P)
    (V : Forest n → Forest n → ℝ) (B : Forest n → Forest n → Circuit P)
    (e : ∀ L M, V L M = (B L M).value x) (F L M : Forest n) :
    route (choose (x i)) V F L M = (route (.draw i) B F L M).value x := by
  induction F generalizing L M with
  | nil => exact e _ _
  | cons a F ih =>
    rw [route,route,Circuit.value,choose,ih,ih]

/-- `lem:send` The edge circuit acts on the continuation after appending the exit forest at its parent. -/
theorem Proof.send_value {P : Type} {n v : ℕ} (d : Design v P) (w : Settings v)
    (x : P → ℝ) (h : encoded d w x) (i : Fin v) (p : Vertex v)
    (V : Continuation n v ℝ) (B : Continuation n v (Circuit P))
    (e : ∀ H, V H = (B H).value x) (F : Forest n) (H : State n v) :
    send w i p V F H = (sendCode d i p B F H).value x := by
  rw [sendCode,Proof.draw_value,h.1]
  exact Proof.edge_value _ _ _ (fun G => e _) _ _ _

/-- `lem:step` Sending all lists in one shared state preserves the full distribution of arrivals. -/
theorem Proof.step_value {P : Type} {n v : ℕ} (N : Network v) (d : Design v P) (w : Settings v)
    (x : P → ℝ) (h : encoded d w x) (i : Fin v)
    (V : Continuation n v ℝ) (B : Continuation n v (Circuit P))
    (e : ∀ H, V H = (B H).value x) (H : State n v) :
    step N (fun j => choose (w.gamma j)) (send w) i V H =
    (step N (fun j => Circuit.draw (d.inheritance j)) (sendCode d) i B H).value x := by
  unfold step
  cases N.parents i with
  | single p => exact Proof.send_value d w x h _ _ _ _ e _ _
  | pair p q =>
    simp only [← h.2 i]
    refine Proof.route_value _ _ _ _ (fun L M => ?_) _ _ _
    exact Proof.send_value d w x h _ _ _ _ (Proof.send_value d w x h _ _ V B e M) _ _

/-- `thm:single` The positive circuit evaluates the coalescent likelihood of an entire labelled gene topology. -/
theorem Proof.topology_value {P : Type} {n v : ℕ} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (h : encoded d w x) (samples : Fin n → Vertex v)
    (T : Topology n) : likelihood N w samples T = (compile N d samples T).value x := by
  unfold likelihood compile
  generalize initial samples = H
  induction schedule v generalizing H with
  | nil => exact Proof.root_value _ _ _ _
  | cons i l ih => exact Proof.step_value N d w x h _ _ _ ih _

lemma prod_value (x : P → ℝ) (L : List (Circuit P)) :
    (multiply L).value x = (L.map (Circuit.value x)).prod := by
  induction L with
  | nil => simp [multiply,Circuit.value]
  | cons a L ih => simp [multiply,Circuit.value,ih]

/-- `thm:joint` The circuit for independent loci averages gene trees within each locus before multiplying. -/
theorem Proof.whole_value {P : Type} (c : Candidate P) (x : P → ℝ) (h : c.validAt x) :
    c.score x = c.program.value x := by
  rw [Candidate.score,Candidate.program,prod_value,List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun l e => ?_
  simp only [Function.comp_apply,Locus.score,Locus.code,Circuit.value,sum_value,List.map_map]
  have k := (Proof.physical l.design x (h l e)).1
  congr 2
  exact List.map_congr_left fun T _ => Proof.topology_value c.network l.design _ x k _ T

end
end WholeGeneML
