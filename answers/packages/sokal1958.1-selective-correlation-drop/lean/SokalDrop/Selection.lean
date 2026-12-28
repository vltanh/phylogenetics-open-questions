module
public import SokalDrop.Geometry
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop
open scoped InnerProductSpace BigOperators

theorem wins_iff {A : Type*} (scores : A → Form) (strict : A → A → Bool)
    (w : A) (pool : List A) (u : ℝ) :
    u ∈ region (winRules scores strict w pool) ↔
      ∀ v ∈ pool, accepts (strict w v) (eval (scores w) u - eval (scores v) u) := by
  have hd (f g : Form) : eval (diff f g) u = eval f u - eval g u := by
    unfold diff eval
    ring
  simp [region, winRules, hd]

theorem seed_iff {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq J] (target : J) (known : J → E) (axis azimuth : E)
    (strict : J × J → J × J → Bool) (seed : J × J) (pairs : List (J × J))
    (hs : seed.1 ≠ seed.2) (hp : ∀ p ∈ pairs, p.1 ≠ p.2) (u : ℝ) :
    let scores := fun p : J × J => edge target known axis azimuth p.1 p.2
    let data := direction target known axis azimuth u
    u ∈ region (winRules scores strict seed pairs) ↔ ∀ p ∈ pairs,
      accepts (strict seed p) (⟪data seed.1,data seed.2⟫_ℝ - ⟪data p.1,data p.2⟫_ℝ) := by
  dsimp only
  rw [wins_iff]
  exact forall_congr' fun p => forall_congr' fun h => by
    rw [edge_eval _ _ _ _ _ hs, edge_eval _ _ _ _ _ (hp p h)]

theorem admissions_iff {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq J] (target : J) (known : J → E) (axis azimuth : E) (strict : J → J → Bool)
    (group : Finset J) (pool ws : List J) (h : eligible group pool ws) (u : ℝ) :
    u ∈ region (admissionRules (edge target known axis azimuth) strict group pool ws) ↔
      admissionWins (direction target known axis azimuth u) strict group pool ws := by
  induction ws generalizing group pool with
  | nil => simp [region, admissionRules, admissionWins]
  | cons w ws ih =>
    obtain ⟨hw,hpool,hrest⟩ := h
    have havg (j : J) (hj : j ∈ pool) :
        eval (meanForm group (edge target known axis azimuth j)) u =
          avgScore group (direction target known axis azimuth u) j := by
      rw [mean_eval]
      unfold avgScore
      congr 1
      exact Finset.sum_congr rfl fun i hi => edge_eval _ _ _ _ _ (fun e => hpool j hj (e ▸ hi))
    have happ (a b : List Constraint) : region (a ++ b) = region a ∩ region b := by
      ext v
      simp [region, or_imp, forall_and]
    rw [admissionRules, happ, Set.mem_inter_iff, wins_iff, admissionWins, ih _ _ hrest]
    apply and_congr_left
    intro _
    exact forall_congr' fun j => forall_congr' fun hj => by rw [havg w hw, havg j hj]

theorem polynomial_region (rules : List Constraint) {z : ℝ} (hz : 0 ≤ z) :
    halfAngle z ∈ region rules ↔
      ∀ r ∈ rules, accepts r.strict (quadratic r.form z) := by
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  have hp : 0 < 1+z^2 := by positivity
  rw [quadratic_eval _ hz]
  cases r.strict <;> simp [accepts, le_div_iff₀ hp, lt_div_iff₀ hp]

theorem measurable_region (rules : List Constraint) : MeasurableSet (region rules) := by
  have hf (f : Form) : Continuous (eval f) := by unfold eval coord crossCoord coord; fun_prop
  induction rules with
  | nil => simp [region]
  | cons r rs ih =>
    have he : region (r :: rs) = {u | accepts r.strict (eval r.form u)} ∩ region rs := by
      ext u
      simp [region]
    rw [he]
    apply MeasurableSet.inter _ ih
    cases r.strict
    · exact measurableSet_le measurable_const (hf _).measurable
    · exact measurableSet_lt measurable_const (hf _).measurable

end SokalDrop
