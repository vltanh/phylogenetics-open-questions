module
public import TemporalRefinement.Results
public noncomputable section

namespace TemporalRefinementChallenge
open TemporalRefinement

theorem shared_safe {m : Bool} {P : Profile} {x y k : ℕ} (hp : good P) (h : Shared P x y) :
    Feasible m P k ↔ Feasible m (restrict P x) k := by
  exact TemporalRefinement.shared_safe hp h

theorem bottom_cap {m : Bool} {P : Profile} {t : Row} {k : ℕ}
    (hp : good P) (hn : 2 ≤ P.taxa.card) (hr : Reduced P) (ht : t ∈ P.rows) (hf : Feasible m P k) :
    (bottoms P.taxa t).card ≤ 2*k := by
  exact TemporalRefinement.bottom_cap hp hn hr ht hf

theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t := by
  exact TemporalRefinement.polytomy_cap hp

theorem binary_oracle (m : Bool) : FPTOn m (fun P _ => allBinary P) := by
  exact TemporalRefinement.binary_oracle m

theorem fpt_resolutions (m : Bool) : FPTBuild m (fun P k => k + resolutionBound P) := by
  exact TemporalRefinement.fpt_resolutions m

theorem certificate {m : Bool} {P : Profile} {k R : ℕ} (hp : good P) (hr : resolutionBound P ≤ R)
    (h : ¬ Feasible m P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ (Finset.range (2^k+1)).sum (fun i => R^i) ∧
      ¬ Feasible m { P with rows := S } k := by
  exact TemporalRefinement.certificate hp hr h

theorem fpt_depth (m : Bool) : FPTBuild m (fun P k => k + maxDegree P + maxDepth P) := by
  exact TemporalRefinement.fpt_depth m

theorem star_optimum {m : ℕ} (hm : 2 ≤ m) :
    Feasible false (starProfile m) (m-1) ∧ ∀ k, Feasible false (starProfile m) k → m-1 ≤ k := by
  exact TemporalRefinement.star_optimum hm

theorem star_binary_obstruction {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ¬ Feasible true (starProfile m) k := by
  exact TemporalRefinement.star_binary_obstruction hm k

end TemporalRefinementChallenge
