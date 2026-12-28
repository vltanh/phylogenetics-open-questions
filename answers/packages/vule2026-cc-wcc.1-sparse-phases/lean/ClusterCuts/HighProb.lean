module

public import ClusterCuts.BernoulliBase

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter
open scoped Classical Topology

variable {X : ℕ → Type} [∀ m, DecidableEq (X m)]

structure Experiment (X : ℕ → Type) [∀ m, DecidableEq (X m)] where
  pool : ∀ m, Finset (X m)
  prob : ∀ m, X m → ℝ
  valid : ∀ᶠ m in atTop, ∀ e ∈ pool m, prob m e ∈ Set.Icc 0 1

namespace Experiment

variable (E : Experiment X)

def whp (P : ∀ m, Finset (X m) → Prop) :=
  Tendsto (fun m => chance (E.pool m) (E.prob m) (fun G => ¬ P m G)) atTop (𝓝 0)

def near (f : ∀ m, Finset (X m) → ℝ) (x : ℝ) :=
  ∀ ε : ℝ, 0 < ε → E.whp (fun m G => |f m G - x| < ε)

variable {E}
variable {P Q : ∀ m, Finset (X m) → Prop}

lemma whp.limit (h : E.whp P) :
    Tendsto (fun m => chance (E.pool m) (E.prob m) (P m)) atTop (𝓝 1) := by
  simpa [chance_not] using h.const_sub 1

lemma whp.from_limit (h : Tendsto (fun m => chance (E.pool m) (E.prob m) (P m))
    atTop (𝓝 1)) : E.whp P := by
  simpa [whp, chance_not] using h.const_sub 1

lemma whp.mono (h : E.whp P)
    (imp : ∀ᶠ m in atTop, ∀ G ⊆ E.pool m, P m G → Q m G) : E.whp Q := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [E.valid] with m hm using chance_nonneg _ _ hm _
  · filter_upwards [E.valid, imp] with m hm hi
    exact chance_mono _ _ hm _ _ (fun G sub => mt (hi G sub))

lemma whp.of_eventually (h : ∀ᶠ m in atTop, ∀ G ⊆ E.pool m, P m G) : E.whp P := by
  have t : E.whp (fun _ _ => True) := by
    apply whp.from_limit
    simp only [chance_true, tendsto_const_nhds]
  exact t.mono (h.mono fun m hm G sub _ => hm G sub)

lemma whp.and (h : E.whp P) (g : E.whp Q) : E.whp (fun m G => P m G ∧ Q m G) := by
  unfold whp at *
  have sum := h.add g
  rw [add_zero] at sum
  apply squeeze_zero' _ _ sum
  · filter_upwards [E.valid] with m hm using chance_nonneg _ _ hm _
  · filter_upwards [E.valid] with m hm
    exact le_trans (chance_mono _ _ hm _ _ (fun G _ => not_and_or.mp))
      (chance_or_le _ _ hm (fun G => ¬ P m G) (fun G => ¬ Q m G))

lemma whp.all {ι : Type*} (s : Finset ι) (P : ι → ∀ m, Finset (X m) → Prop)
    (h : ∀ i ∈ s, E.whp (P i)) : E.whp (fun m G => ∀ i ∈ s, P i m G) := by
  induction s using Finset.induction_on with
  | empty => exact .of_eventually (by simp)
  | @insert a s _ ih =>
    simp only [forall_mem_insert] at *
    exact h.1.and (ih h.2)

lemma whp.forall {ι : Type*} [Fintype ι] (P : ι → ∀ m, Finset (X m) → Prop)
    (h : ∀ i, E.whp (P i)) : E.whp (fun m G => ∀ i, P i m G) := by
  simpa using whp.all (E := E) univ P (fun i _ => h i)

lemma whp.indicator (target : Prop) [Decidable target]
    (h : E.whp (fun m G => P m G ↔ target)) :
    Tendsto (fun m => chance (E.pool m) (E.prob m) (P m)) atTop
      (𝓝 (if target then 1 else 0)) := by
  by_cases ht : target
  · rw [ite_eq_left ht]
    exact (show E.whp P by simpa [ht] using h).limit
  · rw [ite_eq_right ht]
    simpa [whp,ht] using h

variable {f g : ∀ m, Finset (X m) → ℝ} {a b : ℝ}

lemma near.add (h : E.near f a) (k : E.near g b) :
    E.near (fun m G => f m G + g m G) (a+b) := by
  intro ε he
  apply ((h (ε/2) (by positivity)).and (k (ε/2) (by positivity))).mono
  filter_upwards with m G _ hg
  rw [abs_lt]
  obtain ⟨h₁,h₂⟩ := hg
  rw [abs_lt] at h₁ h₂
  constructor <;> linarith

lemma near.sum {ι : Type*} (s : Finset ι) (f : ι → ∀ m, Finset (X m) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, E.near (f i) (a i)) :
    E.near (fun m G => ∑ i ∈ s, f i m G) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact .of_eventually (by simp [he])
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    simp only [sum_insert hi]
    exact h.1.add (ih h.2)

lemma near.compare (h : E.near f a) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 b)) (ab : a ≠ b) :
    E.whp (fun m G => f m G ≤ t m ↔ a < b) := by
  let ε := |a-b|/2
  have pos : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr ab))
  apply (h ε pos).mono
  filter_upwards [Metric.tendsto_nhds.mp ht ε pos] with m hm G _ hg
  rw [Real.dist_eq,abs_lt] at hm
  rw [abs_lt] at hg
  rcases ab.lt_or_gt with l|l
  · simp only [ε, abs_of_neg (sub_neg.mpr l)] at hm hg
    exact iff_of_true (by linarith) l
  · simp only [ε, abs_of_pos (sub_pos.mpr l)] at hm hg
    exact iff_of_false (by linarith) (not_lt.mpr l.le)

end Experiment
end ClusterCuts
