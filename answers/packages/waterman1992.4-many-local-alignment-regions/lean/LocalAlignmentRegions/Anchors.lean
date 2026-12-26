module
public import LocalAlignmentRegions.Pairs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

abbrev hits (p : Alignment k) := pairCount p none none

def Clean (p : Alignment k) :=
  ∀ z ∈ p, leftPart z = some none ↔ rightPart z = some none

@[simp] theorem clean_cons (z : Step k) (p : Alignment k) :
    Clean (z :: p) ↔ (leftPart z = some none ↔ rightPart z = some none) ∧ Clean p := by
  simp [Clean]

theorem markers (xs : List (Fin k)) :
    List.count none (withMarkers xs) = xs.length + 1 := by
  induction xs with
  | nil => simp [withMarkers]
  | cons i xs ih =>
    simp [withMarkers] at ih ⊢
    omega

theorem last (xs : List (Fin k)) : (withMarkers xs).getLast? = some none := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (none :: some i :: withMarkers xs).getLast? = _
    rw [List.getLast?_cons, List.getLast?_cons, ih]
    rfl

theorem entire (xs : List (Fin k)) (a p b : List (Letter k))
    (eq : withMarkers xs = a ++ p ++ b)
    (ge : xs.length + 1 ≤ List.count none p) :
    p = withMarkers xs := by
  have h := markers xs
  rw [eq, List.count_append, List.count_append] at h
  have pre : a = [] := by
    cases a with
    | nil => rfl
    | cons c a =>
      have e := congrArg List.head? eq
      simp [withMarkers] at e
      subst c
      rw [List.count_cons] at h
      simp at h
      omega
  have post : b = [] := by
    by_contra ne
    have e := last xs
    rw [eq, List.getLast?_append] at e
    cases hb : b.getLast? with
    | none => simp [ne] at hb
    | some y =>
      rw [hb] at e
      have : y = none := Option.some.inj e
      subst y
      have pos := List.count_pos_iff.mpr (List.mem_of_getLast? hb)
      omega
  simpa [pre,post] using eq.symm

theorem capacity (p : Alignment k) :
    hits p ≤ List.count none (p.filterMap leftPart) ∧
    hits p ≤ List.count none (p.filterMap rightPart) ∧
    (List.count none (p.filterMap leftPart) = hits p →
     List.count none (p.filterMap rightPart) = hits p → Clean p) := by
  induction p with
  | nil => simp [Clean,hits,pairCount]
  | cons z p ih =>
    simp only [hits, pairCount] at ih
    have step : ∀ a b : Letter k, (a = none ∧ b = none) ∨
        (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none) ∨ (a ≠ none ∧ b ≠ none) := by
      intro a b
      by_cases ha : a = none <;> by_cases hb : b = none <;> simp [ha,hb]
    cases z with
    | paired a b =>
      rcases step a b with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        simp [hits,pairCount,leftPart,rightPart,ha,hb] <;> grind
    | delete a =>
      cases a <;> simp [hits,pairCount,leftPart,rightPart] <;> grind
    | insert b =>
      cases b <;> simp [hits,pairCount,leftPart,rightPart] <;> grind

theorem force (p : Alignment k) (loc : IsLocal (leftWord k) (rightWord k) p)
    (ge : (pairs k).length + 1 ≤ hits p) :
    p.filterMap leftPart = leftWord k ∧ p.filterMap rightPart = rightWord k ∧
    Clean p ∧ hits p = (pairs k).length + 1 := by
  obtain ⟨px,sx,py,sy,ex,ey⟩ := loc
  obtain ⟨l,r,cl⟩ := capacity p
  have x := entire _ px _ sx ex (by simpa using ge.trans l)
  have y := entire _ py _ sy ey (by simpa using ge.trans r)
  refine ⟨x,y,?_⟩
  rw [x,y,markers,markers,List.length_map,List.length_map] at cl
  rw [x,markers,List.length_map] at l
  have eq := le_antisymm l ge
  exact ⟨cl eq.symm eq.symm,eq⟩

theorem ceilingScore (s : Scores k) (h : AnchorScores s) (p : Alignment k) :
    value s p ≤ (hits p : ℝ) * s none none := by
  induction p with
  | nil => simp [value,hits,pairCount]
  | cons z p ih =>
    simp [value,hits,pairCount] at ih
    have nonpos := h.2.2
    cases z with
    | paired a b =>
      by_cases e : a = none ∧ b = none
      · obtain ⟨rfl,rfl⟩ := e
        simp [value,hits,pairCount]
        linarith
      · have a0 := nonpos a b (by tauto)
        simp [value,hits,pairCount,e]
        linarith
    | delete a => simp [value,hits,pairCount]; linarith
    | insert b => simp [value,hits,pairCount]; linarith

end LocalAlignmentRegions
