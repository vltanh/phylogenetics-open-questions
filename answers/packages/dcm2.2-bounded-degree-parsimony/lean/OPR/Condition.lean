module

public import OPR.ConditionDefs
public import OPR.Stability
public import OPR.Distinct

@[expose] public section

namespace OPR

variable {α : Type} [DecidableEq α]

private theorem fixed_row (vars fixed : List α) (χ : BinaryCharacter α)
    (h : (freeActive vars fixed χ).length ≤ 1) (σ ρ : α → Mode) :
    siteScore vars χ (pin fixed σ ρ) = rowValue (conditionedRow vars fixed σ χ) ρ := by
  let f := fun m => siteScore vars χ (pin fixed σ (fun _ => m))
  have hf (m : Mode) : modeTable (f .positive) (f .negative) (f .neutral) m = f m := by
    cases m <;> rfl
  unfold rowValue conditionedRow
  dsimp only
  unfold f at hf
  rw [hf]
  apply site_agree_active
  intro v hv ha
  by_cases hm : v ∈ fixed
  · simp [pin, hm]
  · have hin : v ∈ freeActive vars fixed χ := by simp [freeActive, activeVars, hv, ha, hm]
    have hh : (freeActive vars fixed χ).head? = some v := by
      cases he : freeActive vars fixed χ with
      | nil => simp [he] at hin
      | cons x xs =>
        have hz : xs = [] := List.eq_nil_of_length_eq_zero (by rw [he, List.length_cons] at h; omega)
        subst xs
        have hvx : v = x := by simpa [he] using hin
        simp [hvx]
    simp [pin, hm, hh]

/-- `lem:conditional` With the prescribed modes fixed, the residual objective is a sum of unary terms. -/
theorem conditioned_score (vars fixed : List α) (cs : List (BinaryCharacter α))
    (h : covers vars fixed cs) (σ ρ : α → Mode) :
    binaryProfileScore cs (tree vars (pin fixed σ ρ)) =
      rowScore (cs.map (conditionedRow vars fixed σ)) ρ := by
  unfold binaryProfileScore rowScore
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro χ hχ
  exact fixed_row vars fixed χ (h χ hχ) σ ρ

/-- `lem:conditional` The conditioned optimizer minimizes over all free variables. -/
theorem conditioned_best (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (σ ρ : α → Mode) :
    binaryProfileScore cs (tree vars (conditioned vars fixed cs σ)) ≤
      binaryProfileScore cs (tree vars (pin fixed σ ρ)) := by
  unfold conditioned
  rw [conditioned_score vars fixed cs h, conditioned_score vars fixed cs h]
  apply optimizeRows_correct vars hn
  intro row hm v hv
  obtain ⟨χ,_,rfl⟩ := List.mem_map.mp hm
  change (freeActive vars fixed χ).head? = some v at hv
  have hit := (List.mem_filter.mp (List.mem_of_head? hv)).1
  exact (List.mem_filter.mp hit).1

/-- `thm:cover` Search returns the exact cached score and minimizes over overwrites on the list. -/
theorem search_le (f : (α → Mode) → Nat) (fixed : List α) (σ ρ : α → Mode) :
    (searchModes f fixed σ).2 = f (searchModes f fixed σ).1 ∧
      (searchModes f fixed σ).2 ≤ f (pin fixed ρ σ) := by
  induction fixed generalizing σ with
  | nil =>
    have h : pin [] ρ σ = σ := by funext v; simp [pin]
    simp [h, searchModes]
  | cons v vs ih =>
    let set := fun (m : Mode) (w : α) => if w = v then m else σ w
    let choose := fun m => match m with
        | Mode.positive => searchModes f vs (set .positive)
        | Mode.negative => searchModes f vs (set .negative)
        | Mode.neutral => searchModes f vs (set .neutral)
    have h := bestMode_le (fun m => (choose m).2) (ρ v)
    have hset (m : Mode) : choose m = searchModes f vs (set m) := by cases m <;> rfl
    rw [searchModes]
    constructor
    · let m := bestMode (fun a => (choose a).2)
      change (choose m).2 = f (choose m).1
      rw [hset]
      exact (ih _).1
    refine h.trans ?_
    have hpin : pin (v :: vs) ρ σ = pin vs ρ (set (ρ v)) := by
      funext w
      by_cases hv : w = v
      · subst w
        simp [pin, set]
      · simp [pin, set, hv]
    rw [hset, hpin]
    exact (ih _).2

/-- `thm:cover` Optimizing over the cover suffices for global optimality. -/
theorem cover_optimizer (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (ρ : α → Mode) :
    binaryProfileScore cs (tree vars (optimizeCover vars fixed cs)) ≤
      binaryProfileScore cs (tree vars ρ) := by
  let base := fun _ : α => Mode.neutral
  let f := fun σ => binaryProfileScore cs (tree vars (conditioned vars fixed cs σ))
  have hp : pin fixed (pin fixed ρ base) ρ = ρ := by
    funext v
    by_cases hv : v ∈ fixed <;> simp [pin, hv]
  have hh := conditioned_best vars fixed hn cs h (pin fixed ρ base) ρ
  rw [hp] at hh
  obtain ⟨he,hl⟩ := search_le f fixed base ρ
  rw [he] at hl
  exact hl.trans hh

/-- `thm:cover` The resulting test is exact for arbitrary refinements and ancestral assignments. -/
theorem cover_decision (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeCover vars fixed cs)) ≤ budget := by
  simp only [BinaryOPRFeasible, binary_profile_budget_iff]
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨ρ,hρ⟩ := refinement_coverage vars hn ht
    rw [same_binaryProfileScore hρ] at hs
    exact (cover_optimizer vars fixed hn cs h ρ).trans hs
  · exact fun hs => ⟨_,tree_refines vars _,hs⟩

omit [DecidableEq α] in
/-- `thm:approx` A uniform radius and a long enough comb imply the relative error criterion. -/
theorem total_tolerance (vars : List α) (cs : List (BinaryCharacter α)) (r q : Nat)
    (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r)
    (hs : (2 * q + 1) * r ≤ 2 * vars.length + 1) :
    (2 * q + 1) * totalDistance vars cs ≤ cs.length * (2 * vars.length + 1) := by
  refine (Nat.mul_le_mul_left _ (aggregate_radius vars cs r h)).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hs

/-- `thm:approx` The entire vertex list always suffices as a cover. -/
theorem all_cover (vars : List α) (cs : List (BinaryCharacter α)) : covers vars vars cs := by
  intro χ _
  have h : freeActive vars vars χ = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp [(List.mem_filter.mp hv).1]
  simp [h]

/-- `thm:approx` The selected tree meets a rational approximation ratio against every feasible witness. -/
theorem approximation (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (r q : Nat) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r)
    (t : BTree (Taxon α)) (ht : Skeleton.Refines (skeleton vars) t)
    (es : BinaryProfileExtension cs t) :
    q * binaryProfileScore cs (tree vars (approximate vars cs r q)) ≤ (q + 1) * es.cost := by
  obtain ⟨ρ,hρ⟩ := refinement_coverage vars hn ht
  have hl := binary_profile_lower es
  rw [same_binaryProfileScore hρ] at hl
  refine le_trans ?_ (Nat.mul_le_mul_left (q + 1) hl)
  unfold approximate
  split
  · exact ratio_bound vars _ _ cs q (total_tolerance vars cs r q h ‹_›)
  · exact Nat.mul_le_mul (Nat.le_succ _) (cover_optimizer vars vars hn cs (all_cover vars cs) ρ)

end OPR
