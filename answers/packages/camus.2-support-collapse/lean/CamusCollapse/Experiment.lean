module
public import CamusCollapse.ExperimentData
public import CamusCollapse.Risk
public import CamusCollapse.Phase
import Mathlib.Tactic

@[expose] public noncomputable section
namespace CamusCollapse

open Finset
open scoped Classical

theorem defaultRecovery (k : ℕ) (ρ : ℝ) (f : Vector)
    (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    1 - risk k (1/2) ρ f {0, 1} =
      ∑ x : Fin k → Option Label,
        if 3 * counts x 2 < counts x 0 ∧ 3 * counts x 2 < counts x 1 then
          mass ρ f x else 0 := by
  have joint := (jointLaw k ρ f hf hr hr').2
  unfold risk
  conv_lhs => lhs; rw [← joint]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hn (i : Label) : 0 ≤ counts x i :=
    sum_nonneg fun _ _ => by split <;> norm_num
  have test : allKeep (1/2) (counts x) {0, 1} ↔
      3 * counts x 2 < counts x 0 ∧ 3 * counts x 2 < counts x 1 := by
    rw [pair_iff _ _ (by norm_num) (by norm_num) hn]
    unfold paired gap
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [test]
  split <;> simp

theorem selectedMass (x s : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (fun i => (if s ≤ 1 then high x i else 0) +
          (if s ≤ 11/20 then full x i - high x i else 0)) =
      (if s ≤ 11/20 then full x else high x) ∧
    (∀ i, high x i ≤ full x i) ∧
    (keepAlways (if s ≤ 11/20 then full x else high x) {0, 1} ↔
      (s ≤ 11/20 ∧ 596/621 < x) ∨ (11/20 < s ∧ x < 17/42)) := by
  have _ := hs
  refine ⟨?_, ?_, ?_⟩
  · funext i
    by_cases h : s ≤ 11/20 <;> simp [hs',h]
  · intro i
    rw [fullMass]
    fin_cases i <;> norm_num [high,trueLaw,harmHigh] <;> linarith
  · have test (v : Vector) (hn : ∀ i, 0 ≤ v i) :
        keepAlways v {0, 1} ↔ paired (1/2) v :=
      pair_iff _ _ (by norm_num) (by norm_num) hn
    have acc := (matchAccuracy x hx hx').1
    by_cases h : s ≤ 11/20
    · rw [ite_eq_left h, test (full x) acc.2.2.2.1, fullMass]
      norm_num [paired, gap, h, not_lt.mpr h]
      constructor
      · rintro ⟨_,a⟩
        linarith
      · intro a
        constructor <;> linarith
    · rw [ite_eq_right h, test _ (fun i => (acc.1 i).1)]
      norm_num [paired,gap,high,trueLaw,harmHigh,h,lt_of_not_ge h]
      constructor
      · rintro ⟨_,a⟩
        linarith
      · intro a
        constructor <;> linarith

theorem extraErrors {α : Type} [DecidableEq α] (base truth fit : Finset α) :
    ((base ∪ fit) \ (base ∪ truth)).card + ((base ∪ truth) \ (base ∪ fit)).card =
    ((fit \ base) \ (truth \ base)).card + ((truth \ base) \ (fit \ base)).card := by
  have reduce (A B : Finset α) : (base ∪ A) \ (base ∪ B) = (A \ base) \ (B \ base) := by
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  rw [reduce, reduce]

theorem certificateSound (data : List Fit) (i : Fin 4) (best next loss : ℕ)
    (h : certified data i best next loss = true) (hlt : next < best) :
    (∃ r ∈ data, gainAt i r = best) ∧
    (∃ r ∈ data, gainAt i r = next) ∧
    (∀ r ∈ data, gainAt i r < best → gainAt i r ≤ next) ∧
    (∀ r ∈ data, gainAt i r ≤ best) ∧
    (∀ r ∈ data, (∀ s ∈ data, gainAt i s ≤ gainAt i r) →
      gainAt i r = best ∧ clusterLoss r.1 = loss) := by
  simp only [certified, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨w, hw, he⟩, hn⟩, bound⟩ := h
  refine ⟨⟨w,hw,he⟩,hn,?_,?_,?_⟩
  · intro r hr hsub
    exact (bound r hr).resolve_left (fun H => hsub.ne H.1)
  · intro r hr
    rcases bound r hr with ⟨h₁,_⟩ | h₂
    · exact h₁.le
    · exact h₂.trans hlt.le
  · intro r hr opt
    rcases bound r hr with H | H
    · exact H
    · have := opt w hw
      omega

set_option maxHeartbeats 2000000 in
theorem pairedWitnesses :
    certified benchmark 0 174 164 5 = true ∧
    certified benchmark 1 126 121 0 = true ∧
    certified benchmark 2 62 55 0 = true ∧
    certified benchmark 3 143 138 5 = true := by
  decide +kernel

theorem witnessOptima (i : Fin 4) (r : Fit) (hr : r ∈ benchmark)
    (opt : ∀ s ∈ benchmark, gainAt i s ≤ gainAt i r) :
    gainAt i r = ![174, 126, 62, 143] i ∧ clusterLoss r.1 = ![5, 0, 0, 5] i := by
  obtain ⟨a,b,c,d⟩ := pairedWitnesses
  fin_cases i
  · exact (certificateSound _ _ _ _ _ a (by decide)).2.2.2.2 r hr opt
  · exact (certificateSound _ _ _ _ _ b (by decide)).2.2.2.2 r hr opt
  · exact (certificateSound _ _ _ _ _ c (by decide)).2.2.2.2 r hr opt
  · exact (certificateSound _ _ _ _ _ d (by decide)).2.2.2.2 r hr opt

end CamusCollapse
