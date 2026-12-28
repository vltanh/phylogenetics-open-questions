module

public import LinkedNetwork.Poisson

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {α : Type} {p : Plan α} {F G : α → ℝ} {d : ℝ}

lemma certified_step {a : Stage α} (ha : a.sound) (hF : unitPay F) (n : ℕ) :
    Law (a.approx n) ∧ unitPay (a.exact F) ∧
    ∀ s, |a.exact F s - a.approx n F s| ≤ a.radius n := by
  cases a with
  | instant K => exact ⟨ha, Law.unit (K := K) ha hF, by simp [Stage.exact, Stage.approx, Stage.radius]⟩
  | arc x K => exact Proof.edge ha.1 ha.2 hF n

/-- `thm:compose` A sequence of routing and edge operations adds its local error bounds. -/
theorem Proof.compose {α : Type} {p : Plan α} {F G : α → ℝ} {d : ℝ}
    (hp : sound p) (hF : unitPay F) (hg : ∀ x, |F x - G x| ≤ d) (n : ℕ) :
    Law (approxPlan n p) ∧ unitPay (exactPlan p F) ∧
    ∀ s, |exactPlan p F s - approxPlan n p G s| ≤ budget n p + d := by
  induction p with
  | nil =>
    refine ⟨⟨fun h x => h x, fun _ _ => rfl, fun _ _ _ => rfl⟩, hF, ?_⟩
    simpa [exactPlan, approxPlan, budget] using hg
  | cons a p ih =>
    obtain ⟨hk,hf,h⟩ := ih (fun y hy => hp y (by simp [hy]))
    obtain ⟨hl,hu,b⟩ := certified_step (hp a (by simp)) hf n
    refine ⟨hl.comp hk, hu, fun s => ?_⟩
    have c := (Proof.contract hl hf h).2 s
    have e := (abs_sub_le _ _ _).trans (add_le_add (b s) c)
    simpa only [approxPlan, exactPlan, List.foldr_cons, budget, List.map_cons, List.sum_cons, add_assoc] using e

/-- `lem:vanishing` Every fixed finite plan has vanishing truncation budget. -/
theorem Proof.budget_limit {α : Type} (p : Plan α) :
    Filter.Tendsto (fun n => budget n p) Filter.atTop (nhds 0) := by
  induction p with
  | nil => simp [budget]
  | cons a p ih =>
    have b : Tendsto (fun n => a.radius n) atTop (𝓝 0) := by
      cases a with
      | instant K => exact tendsto_const_nhds
      | arc x K => exact coeff_zero x
    simpa only [budget, List.map_cons, List.sum_cons, add_zero] using b.add ih

end
end LinkedNetwork
