module
public import SharpDominance.Results
public section
noncomputable section

namespace SharpDominanceChallenge
open SharpDominance SharpDominance.Dir

theorem event_join (e : Edge k α) (s t : Dir) (R : List (Event α)) :
    run e s R - run e t R =
      match R with
      | [] => 0
      | u::_ => rebate e t (eventDir u) - rebate e s (eventDir u) := by
  exact SharpDominance.event_join e s t R

theorem projected_join (e : Edge k α) (P R : Aln k α) :
    run e tie (project e (P++R)) = run e tie (project e P) + run e (past e P) (project e R) ∧
    run e (past e P) (project e R) = run e tie (project e R) - rebate e (past e P) (first e R) := by
  exact SharpDominance.projected_join e P R

theorem join_score (E : List (Edge k α)) (P R : Aln k α) :
    score E (P++R) = score E P + score E R -
      (E.map fun e => rebate e (past e P) (first e R)).sum := by
  exact SharpDominance.join_score E P R

theorem difference (E : List (Edge k α)) (P Q R : Aln k α) :
    score E (P++R) - score E (Q++R) = score E P - score E Q +
      (E.map fun e => gain e P Q (first e R)).sum := by
  exact SharpDominance.difference E P Q R

theorem incumbent (E : List (Edge k α)) (P R : Aln k α) (w : Row k → List α)
    (L : Edge k α → ℝ) (hL : lowerBounds E P w L) (hr : spells R w) :
    score E P + (E.map L).sum ≤ score E (P++R) := by
  exact SharpDominance.incumbent E P R w L hL hr

theorem discard_cell (E : List (Edge k α)) (w : Row k → List α) (rep all : Set (Aln k α))
    (allowed : Aln k α → Prop) (U : ℝ) (hw : ∀ R, allowed R → spells R w)
    (cover : covered allowed E rep all) (high : ∀ P ∈ rep, ∃ L,
      lowerBounds E P w L ∧ U < score E P + (E.map L).sum) :
    ∀ Q ∈ all, ∀ R, allowed R → U < score E (Q++R) := by
  exact SharpDominance.discard_cell E w rep all allowed U hw cover high

theorem orientation_max (e : Edge k α) (s t f : Dir) :
    rebate e t f - rebate e s f ≤ rebate e t t - rebate e s t := by
  exact SharpDominance.orientation_max e s t f

theorem free_witness (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    ∃ R, spells R w ∧ ∀ e ∈ E, first e R = if bothLive e w then past e Q else forcedDir e w := by
  exact SharpDominance.free_witness E P Q w

theorem free_max (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    IsGreatest (fullDiffs E P Q (fun R => spells R w))
      (score E P - score E Q + freeGain E P Q w) := by
  exact SharpDominance.free_max E P Q w

theorem dominance_iff (E : List (Edge k α)) (P Q : Aln k α)
    (allowed : Aln k α → Prop) (M : ℝ) (hm : IsGreatest (fullDiffs E P Q allowed) M) :
    (∀ R, allowed R → score E (P++R) ≤ score E (Q++R)) ↔ M ≤ 0 := by
  exact SharpDominance.dominance_iff E P Q allowed M hm

theorem free_iff (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    (∀ R, spells R w → score E (P++R) ≤ score E (Q++R)) ↔
      score E P - score E Q + freeGain E P Q w ≤ 0 := by
  exact SharpDominance.free_iff E P Q w

theorem profile_max (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    IsGreatest (fullDiffs E P Q (Merge A B))
      (score E P - score E Q + profileGain E P Q A B) := by
  exact SharpDominance.profile_max E P Q A B side ha hb hc

theorem profile_iff (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    (∀ R, Merge A B R → score E (P++R) ≤ score E (Q++R)) ↔
      score E P - score E Q + profileGain E P Q A B ≤ 0 := by
  exact SharpDominance.profile_iff E P Q A B side ha hb hc

theorem profile_le_free (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    profileGain E P Q A B ≤ freeGain E P Q (suffixWords A B) := by
  exact SharpDominance.profile_le_free E P Q A B side ha hb hc

theorem quadratic_gap (m : Nat) (hm : 0 < m) :
    let c := typeCol m
    let E := copies m
    let P := ([c [0],c [2],c [3],c [1]] : Aln (4*m) Unit)
    let Q := ([c [2],c [0],c [1],c [3]] : Aln (4*m) Unit)
    let A := [c [0,1]]
    let B := [c [2,3]]
    Merge [c [0],c [1]] [c [2],c [3]] P ∧ Merge [c [0],c [1]] [c [2],c [3]] Q ∧
      score E P = 8 * (m : ℝ)^2 ∧ score E Q = score E P ∧
      freeGain E P Q (suffixWords A B) = 2 * (m : ℝ)^2 ∧ profileGain E P Q A B = 0 := by
  exact SharpDominance.quadratic_gap m hm

end SharpDominanceChallenge
