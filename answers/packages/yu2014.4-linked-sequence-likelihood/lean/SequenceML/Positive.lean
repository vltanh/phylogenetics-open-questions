module

public import SequenceML.Mass

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


def validTrace (tr : Trace n) := ∀ a ∈ tr, 0 ≤ a.2

lemma valid_push (c : Clock) (F : Forest n) {tr : Trace n} {t : ℝ} (e : validTrace tr)
    (b : 0 ≤ t) : validTrace (segment c F t tr) := by
  intro a h
  rcases List.mem_append.mp h with k|k
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp k
    exact mul_nonneg (by unfold Clock.speed;positivity) b
  exact e _ k

lemma walk_nonnegative (x y : Alignment n s) {tr : Trace n} (a : validTrace tr) :
    0 ≤ walk x tr y := by
  induction tr generalizing y with
  | nil => rw [walk]; split <;> norm_num
  | cons p tr ih =>
    rcases p with ⟨b,t⟩
    have u : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (a (b,t) (by simp)))
    rw [walk]
    refine sum_nonneg fun _ _ => mul_nonneg (prod_nonneg (fun _ _ => ?_))
      (ih _ (fun i g => a _ (by simp [g])))
    unfold jc
    exact add_nonneg (div_nonneg (sub_nonneg.mpr u) (by norm_num)) (by split <;> positivity)

lemma root_nonnegative (c : Clock) (x : Alignment n s) (k : ℕ) (F : Forest n)
    (tr : Trace n) (a : validTrace tr) : 0 ≤ ancestral c x k F tr := by
  have b {tr} (e : validTrace tr) : 0 ≤ density x tr :=
    div_nonneg (sum_nonneg fun _ _ => walk_nonnegative _ _ e) (by positivity)
  induction k generalizing F tr with
  | zero => exact b a
  | succ k ih =>
    rw [ancestral]
    split
    · exact b a
    apply List.sum_nonneg
    intro _ h
    obtain ⟨G,_,rfl⟩ := List.mem_map.mp h
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun t p =>
      mul_nonneg (Real.exp_nonneg _) (ih G _ (valid_push c F a (le_of_lt p))))

lemma edge_nonnegative (c : Clock) (V : Forest n → Trace n → ℝ)
    (p : ∀ F tr, validTrace tr → 0 ≤ V F tr) (k : ℕ) (F : Forest n) (t : ℝ)
    (tr : Trace n) (a : validTrace tr) (b : 0 ≤ t) : 0 ≤ finiteEdge c V k F t tr := by
  induction k generalizing F t tr with
  | zero => exact mul_nonneg (Real.exp_nonneg _) (p F _ (valid_push c F a b))
  | succ k ih =>
    rw [finiteEdge]
    refine add_nonneg (mul_nonneg (Real.exp_nonneg _) (p F _ (valid_push c F a b))) ?_
    apply List.sum_nonneg
    intro _ h
    obtain ⟨G,_,rfl⟩ := List.mem_map.mp h
    exact intervalIntegral.integral_nonneg b fun u e =>
      mul_nonneg (Real.exp_nonneg _) (ih G _ _ (valid_push c F a e.1) (sub_nonneg.mpr e.2))

lemma route_nonnegative (g : ℝ) (a : g ∈ Set.Icc (0:ℝ) 1)
    (V : Forest n → Forest n → ℝ) (h : ∀ L M, 0 ≤ V L M) (F L M : Forest n) :
    0 ≤ route g V F L M := by
  induction F generalizing L M with
  | nil => exact h _ _
  | cons b F ih =>
    rw [route]
    exact add_nonneg (mul_nonneg a.1 (ih _ _)) (mul_nonneg (sub_nonneg.mpr a.2) (ih _ _))

def nonnegative (V : Law n v) := ∀ H tr, validTrace tr → 0 ≤ V H tr

lemma step_nonnegative (d : Design v P) (w : Settings v) (a : ∀ i p, 0 ≤ w.duration i p)
    (b : ∀ i, w.gamma i ∈ Set.Icc (0:ℝ) 1) (N : Network v) (i : Fin v) (V : Law n v)
    (h : nonnegative V) : nonnegative (step N d w i V) := by
  have t (p : Vertex v) (F : Forest n) (W : Law n v) (k : nonnegative W) :
      nonnegative (send d w i p W F) := fun H tr y =>
    edge_nonnegative _ _ (fun _ => k _) _ _ _ tr y (a i p)
  intro H tr y
  rw [step]
  cases N.parents i with
  | single p => exact t p _ V h _ _ y
  | pair p q => exact route_nonnegative _ (b i) _ (fun L M => t p L _ (t q M V h) _ tr y) _ _ _

/-- `thm:law` Every admissible population network induces a probability distribution on whole alignments. -/
theorem Proof.network_law {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (x : P → ℝ) (h : allowed d x) (atNode : Fin n → Vertex v) :
    (∀ o : Alignment n s, 0 ≤ likelihood N d (parameters d x) atNode o) ∧
    ∑ o : Alignment n s, likelihood N d (parameters d x) atNode o = 1 := by
  obtain ⟨e,t,b⟩ := Proof.settings _ _ h
  refine ⟨fun o => ?_,Proof.normalization _ _ _ _ e _⟩
  have k (l : List (Fin v)) : nonnegative (l.foldr (step N d (parameters d x)) (finalLaw d.root o)) := by
    induction l with
    | nil => exact fun _ _ y => root_nonnegative _ _ _ _ _ y
    | cons i l ih => exact step_nonnegative d _ t b _ _ _ ih
  exact k _ _ _ (by simp [validTrace])

end
end SequenceML
