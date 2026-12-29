module

public import WholeGeneML.Dates
public import WholeGeneML.Grid

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]

omit [Fintype I] [∀ i, Fintype (S i)] in
lemma decide_value (x : P → ℝ) (b : P × Bool) :
    (decision b).value x = chance x b := by
  simp only [decision,chance]
  split <;> simp [Circuit.value]

/-- `lem:history` Within an event order the density of a compatible history is an exponential times a routing circuit. -/
theorem Proof.history_value {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (h : History S P) (x : P → ℝ) (t : Slots S ℝ) :
    h.density x t = h.code.eval x t := by
  simp only [History.density,History.code,Term.eval,exposure,← sum_neg_distrib,
    Real.exp_sum,prod_value,List.map_map,Function.comp_def,decide_value]
  simp_rw [neg_mul]

lemma entry_value (l : List (List (History S P))) (x : P → ℝ) (t : Slots S ℝ) :
    total (entries l) x t =
      (l.map fun G => (G.map (History.density x t)).sum).sum / (l.length:ℝ) := by
  have b (L : List (History S P)) :
      ((L.map fun h => { h.code with routing := .div h.code.routing l.length }).map
        (Term.eval x t)).sum =
        (L.map (History.density x t)).sum / (l.length:ℝ) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,add_div,
        Proof.history_value]
      simp [Term.eval,Circuit.value,mul_div_assoc]
  rw [total,entries,b,List.map_flatten,List.sum_flatten,List.map_map]
  rfl

lemma eval_joint (a b : Term S P) (x : P → ℝ) (t : Slots S ℝ) :
    (a.mul b).eval x t = a.eval x t * b.eval x t := by
  simp only [Term.eval,Term.mul,Circuit.value,exposure,Nat.cast_add,add_mul,sum_add_distrib,
    neg_add,Real.exp_add]
  ring

lemma first_joint (a : Term S P) (l : List (Term S P)) (x : P → ℝ) (t : Slots S ℝ) :
    total (l.map a.mul) x t = a.eval x t * total l x t := by
  unfold total
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,eval_joint,List.map_cons,List.sum_cons,mul_add]

lemma product_total (l m : List (Term S P)) (x : P → ℝ) (t : Slots S ℝ) :
    total (l.flatMap fun a => m.map a.mul) x t = total l x t * total m x t := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.flatMap_cons]
    change total _ x t = (a.eval x t + total l x t)*_
    rw [add_mul,← first_joint,← ih]
    simp only [total,List.map_append,List.sum_append]

/-- `thm:dated` The whole dated likelihood expands into positive exponential terms even with several gene trees per locus. -/
theorem Proof.dated_value {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (d : Data S P) (x : P → ℝ) (t : Slots S ℝ) :
    dated d x t = total (joined d) x t := by
  induction d with
  | nil => simp [dated,joined,total,Term.eval,exposure,Circuit.value]
  | cons l d ih =>
    rw [joined,product_total,← ih,entry_value]
    rfl

end
end WholeGeneML
