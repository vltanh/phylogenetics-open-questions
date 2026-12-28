module
public import LocalAlignmentRegions.Distinct
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

theorem strictSummary {k : ℕ} (s : Scores k) (h : AnchorScores s)
    (strict : ∀ i j, i ≤ j → s (some i) (some j) ≠ -2) :
    ∃ p, Optimal s p ∧ (∀ q, Optimal s q → SameSummary p q) ∧
      ∀ i j, i ≤ j → pairCount p (some i) (some j) =
        if -2 < s (some i) (some j) then 1 else 0 := by
  refine ⟨_,optimalPlan s h,?_,?_⟩
  · intro q win
    obtain ⟨eq,f,_⟩ := anyBest s h win
    exact (bestFit _ _ _ f).2 (fun a m => strict _ _ ((listed a).mp m)) eq
  · intro i j le
    have m : (i,j) ∈ pairs k := (listed _).mpr le
    rw [counted s _ (fun a ha => (listed _).mp ha) i j le,
      List.count_eq_one_of_mem (distinct k) m]
    rfl

def agrees (s t : Scores k) (a : Item k) :=
  if -2 < sub t a then -2 ≤ sub s a else sub s a ≤ -2

theorem intervalAgree (s t : Scores k) (a : Item k) :
    value s (mark :: pick t a) = value s (mark :: pick s a) ↔ agrees s t a := by
  rw [value_pick,pick,agrees]
  split
  · simp [mark,along,value,sub]
  · have eq : value s (mark :: across a) = s none none + -2 := by
      simp [mark,across,value]; ring
    rw [eq, add_right_inj]
    exact eq_comm.trans max_eq_right_iff

theorem planCompare (s t : Scores k) (ts : List (Item k)) :
    value s (plan t ts) = value s (plan s ts) ↔ ∀ a ∈ ts, agrees s t a := by
  induction ts with
  | nil => simp [plan]
  | cons a ts ih =>
    have l := (compare s a (pick t a) (by unfold pick; split <;> simp)).1
    have r := (bestFit s ts _ (fits_plan t ts)).1
    rw [plan, plan, value_append, value_append, List.forall_mem_cons,
      ← intervalAgree, ← ih]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h,e⟩
      rw [h,e]

theorem planOpt (s t : Scores k) (hs : AnchorScores s) :
    Optimal s (plan t (pairs k)) ↔ ∀ a ∈ pairs k, agrees s t a := by
  rw [← planCompare]
  constructor
  · intro h
    exact (anyBest s hs h).1
  · intro e
    exact ⟨legal t, fun p hp => e.symm ▸ (optimalPlan s hs).2 p hp⟩

abbrev Coordinates (k : ℕ) := ↥(pairs k).toFinset

def coord (i j : Fin k) : Coordinates k :=
  ⟨(min i j,max i j), List.mem_toFinset.mpr ((listed _).mpr (min_le_max))⟩

def triScore (m : Coordinates k → Fin 3) : Scores k
  | none, none => 2 * ((pairs k).length : ℝ) + 1
  | some i, some j => ((m (coord i j)).val : ℝ) - 3
  | _, _ => -3

theorem anchorTri (m : Coordinates k → Fin 3) : AnchorScores (triScore m) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [triScore,coord,min_comm,max_comm]
  refine ⟨by simp [triScore],?_⟩
  intro a b h
  cases a <;> cases b <;> simp [triScore] at h ⊢


def endpoint (m : Coordinates k → Fin 3) (high : Bool) (p : Coordinates k) : Fin 3 :=
  if m p = 1 ∧ high then 2 else m p

theorem endsAgree (m : Coordinates k → Fin 3) (high : Bool) :
    Optimal (triScore m) (plan (triScore (endpoint m high)) (pairs k)) := by
  rw [planOpt _ _ (anchorTri m)]
  rintro ⟨i,j⟩ _
  simp only [agrees,sub,triScore,endpoint]
  generalize m (coord i j) = t
  cases high <;> fin_cases t <;> norm_num

theorem dominatesEnds (m t : Coordinates k → Fin 3) (p : Coordinates k)
    (both : ∀ high, Optimal (triScore t) (plan (triScore (endpoint m high)) (pairs k))) :
    ((m p).val ≤ 1 → (t p).val ≤ 1) ∧ (1 ≤ (m p).val → 1 ≤ (t p).val) := by
  have ord := (listed _).mp (List.mem_toFinset.mp p.property)
  have same : coord p.val.1 p.val.2 = p := by
    apply Subtype.ext
    simp [coord,min_eq_left ord, max_eq_right ord]
  have equal (high) := (planOpt _ _ (anchorTri t)).mp (both high) p.val
    (List.mem_toFinset.mp p.property)
  have low := equal false
  have upper := equal true
  simp only [agrees,sub,triScore,same,endpoint] at low upper
  generalize m p = x, t p = y at low upper ⊢
  fin_cases x <;> fin_cases y <;> norm_num <;> norm_num at low
  norm_num at upper

theorem different (k : ℕ) : Function.Injective
    (fun m : Coordinates k → Fin 3 => {p | Optimal (triScore m) p}) := by
  intro m t eq
  funext p
  have f (high) := (Set.ext_iff.mp eq _).mp (endsAgree m high)
  have g (high) := (Set.ext_iff.mp eq _).mpr (endsAgree t high)
  have a := dominatesEnds m t p f
  have b := dominatesEnds t m p g
  omega

theorem tieCells (k : ℕ) :
    ∃ f : Fin (3 ^ (k * (k+1) / 2)) → Set (Alignment k),
      Function.Injective f ∧ ∀ i, ∃ s : Scores k, AnchorScores s ∧ f i = {p | Optimal s p} := by
  have count : Fintype.card (Coordinates k → Fin 3) = 3 ^ (k * (k+1) / 2) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    unfold Coordinates
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (distinct k),numPairs]
  let e := (Fintype.equivFinOfCardEq count).symm
  exact ⟨_,(different k).comp e.injective,fun i => ⟨_,anchorTri (e i),rfl⟩⟩

end LocalAlignmentRegions
