module

public import NetworkPrecision.Read
public import NetworkPrecision.Common

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {Ω : Type} [MeasurableSpace Ω]

lemma reads_evolve (clock pair : Ω → ℕ → ℝ) (sw : Bool)
    (h : ∀ j, Measurable (fun w => clock w j)) (g : ∀ j, Measurable (fun w => pair w j))
    (fuel j : ℕ) {budget : Ω → ℝ} (a : Measurable budget) (xs : Forest X) :
    reads (fun w => evolve (clock w) (pair w) sw fuel j (budget w) xs) := by
  induction fuel generalizing j budget xs with
  | zero => simp only [evolve];exact .const _
  | succ k ih =>
    let r := ((xs.length : ℝ) * ((xs.length : ℝ) - 1)) / 2
    let wait := fun w => -Real.log (1 - clock w j) / r
    have b : Measurable wait := ((measurable_const.sub (h j)).log.neg).div_const r
    have q : MeasurableSet {w | sw = true ∨ wait w ≤ budget w} := by
      cases sw
      · simp only [Bool.false_eq_true,false_or]
        exact measurableSet_le b a
      simp
    by_cases d : xs.length < 2
    · simp only [evolve,d,ite_true]
      exact .const _
    simp only [evolve,d,ite_false]
    refine reads.ite q ?_ (.const _)
    exact (reads_merge (g j) xs).bind
      (fun ys w => evolve (clock w) (pair w) sw k (j+1) (budget w - wait w) ys)
      (fun ys => ih _ (a.sub b) ys)

lemma reads_send (v p : Vertex n) (xs : Forest X) :
    reads (fun u => send t u false v p xs) := by
  exact reads_evolve _ _ _ (fun j => measurable_draw 0 v p j)
    (fun j => measurable_draw 1 v p j) _ _ measurable_const xs

omit [DecidableEq X] in
lemma reads_groups (v : Vertex n) (xs : Forest X) :
    reads (fun u => groups u false v xs) := by
  apply reads.partition
  intro a
  simp only [decide_eq_true_eq]
  exact measurableSet_lt (measurable_draw 2 v v _) measurable_const

lemma reads_step (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (st : State n X) (v : Vertex n) : reads (fun u => step N t u false st v) := by
  let xs := st v ++ births N v
  rcases N.cases v with ⟨e,_,_⟩|⟨p,e,_⟩|⟨p,q,e,_,_⟩
  · simp only [step,e]
    exact .const _
  · simp only [step,e]
    exact (reads_send (t := t) v p xs).map (put st p)
  simp only [step,e]
  refine (reads_groups v xs).bind (fun g u => put (put st p (send t u false v p
    (g.1.map Prod.fst))) q (send t u false v q (g.2.map Prod.fst))) ?_
  intro g
  exact (reads_send (t := t) v p _).bind
    (fun ys u => put (put st p ys) q (send t u false v q (g.2.map Prod.fst)))
    (fun ys => (reads_send (t := t) v q _).map (put (put st p ys) q))

lemma reads_run (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (st : State n X) (vs : List (Vertex n)) :
    reads (fun u => vs.foldl (step N t u false) st) := by
  induction vs generalizing st with
  | nil => exact .const _
  | cons v vs ih =>
    exact (reads_step N t st v).bind (fun st' u => vs.foldl (step N t u false) st') ih

lemma reads_finish (xs : Forest X) :
    reads (fun u : Noise n (Fintype.card X) => finish u false xs) := by
  let r := Fin.last n
  have a := reads_evolve (Ω := Noise n (Fintype.card X)) (fun _ _ => 0)
    (fun u => draw u 1 r r) true (fun _ => measurable_const)
    (fun j => measurable_draw 1 r r j) (Fintype.card X) 0 (measurable_const (a := 0)) xs
  exact a.map (fun l => l.foldl (fun seen branch => seen ∪ branch.clades) ∅)

lemma reads_emitted (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) :
    reads (fun u => emittedTree N t u false) := by
  simp only [emit,ancestry]
  exact (reads_run N t (fun _ => []) (order n)).bind
    (fun st u => finish u false (st (Fin.last n))) (fun _ => reads_finish _)

lemma measurable_tilt {k : ℕ} (γ : Vertex n → ℝ) : Measurable (tilt (k := k) γ) := by
  apply Measurable.of_eval
  intro i
  by_cases b : i.1 = 2
  · simpa only [tilt,b,ite_true] using (measurable_pi_apply (X := fun _ : DrawIndex n k => ℝ)
      i).add_const (1/2 - γ i.2.1)
  simp only [tilt,b,ite_false]
  exact measurable_pi_apply _

lemma reads_gene (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) : reads (gene N t γ) :=
  fun P => measurable_tilt γ ((reads_emitted N t) P)

end
end NetworkPrecision
