module
public import LocalAlignmentRegions.Anchors
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

abbrev Item (k : ℕ) := Fin k × Fin k
abbrev mark : Step k := .paired none none
abbrev along (a : Item k) : Alignment k := [.paired (some a.1) (some a.2)]
abbrev across (a : Item k) : Alignment k := [.delete (some a.1), .insert (some a.2)]
abbrev back (a : Item k) : Alignment k := [.insert (some a.2), .delete (some a.1)]

def Fits (ts : List (Item k)) (p : Alignment k) :=
  p.filterMap leftPart = withMarkers (ts.map Prod.fst) ∧
  p.filterMap rightPart = withMarkers (ts.map Prod.snd) ∧ Clean p

theorem startMark (ts : List (Item k)) (p : Alignment k) (h : Fits ts p) :
    ∃ r, p = mark :: r ∧ Clean r ∧
    r.filterMap leftPart = (ts.map Prod.fst).flatMap (fun a => [some a,none]) ∧
    r.filterMap rightPart = (ts.map Prod.snd).flatMap (fun a => [some a,none]) := by
  cases p with
  | nil => simp [Fits, withMarkers] at h
  | cons z p =>
    cases z <;> simp [Fits,leftPart,rightPart,withMarkers] at h <;> grind

theorem emptyFit (p : Alignment k) (h : Fits [] p) : p = [mark] := by
  obtain ⟨r,rfl,_,x,y⟩ := startMark _ _ h
  cases r with
  | nil => rfl
  | cons z r => cases z <;> simp [leftPart,rightPart] at x y

theorem peel (a : Item k) (ts : List (Item k)) (p : Alignment k) (h : Fits (a::ts) p) :
    ∃ w r, (w = along a ∨ w = across a ∨ w = back a) ∧
      p = (mark :: w) ++ r ∧ Fits ts r := by
  obtain ⟨w,rfl,c,x,y⟩ := startMark _ _ h
  cases w with
  | nil => simp at x
  | cons z t =>
    cases z with
    | paired i j =>
      simp [leftPart] at x
      simp [rightPart] at y
      refine ⟨along a,t,Or.inl rfl,?_,?_,?_,(clean_cons _ _).mp c |>.2⟩
      · rw [x.1,y.1]; rfl
      · exact x.2
      · exact y.2
    | delete i =>
      simp [leftPart] at x
      cases t with
      | nil => simp [List.filterMap_cons,rightPart] at y
      | cons z r =>
        cases z with
        | paired i' j =>
          simp [leftPart] at x
          simp [List.filterMap_cons,rightPart] at y
          simp [leftPart,rightPart] at c
          grind
        | delete i' =>
          simp [leftPart] at x
          simp [leftPart,rightPart] at c
          grind
        | insert j =>
          simp [List.filterMap_cons,rightPart] at y
          refine ⟨across a,r,Or.inr (Or.inl rfl),?_,?_,?_,?_⟩
          · rw [x.1,y.1]; rfl
          · exact x.2
          · exact y.2
          · simp only [clean_cons] at c
            exact c.2.2
    | insert j =>
      simp [rightPart] at y
      cases t with
      | nil => simp [List.filterMap_cons,leftPart] at x
      | cons z r =>
        cases z with
        | paired i j' =>
          simp [List.filterMap_cons,leftPart] at x
          simp [rightPart] at y
          simp [leftPart,rightPart] at c
          grind
        | insert j' =>
          simp [rightPart] at y
          simp [leftPart,rightPart] at c
          grind
        | delete i =>
          simp [List.filterMap_cons,leftPart] at x
          refine ⟨back a,r,Or.inr (Or.inr rfl),?_,?_,?_,?_⟩
          · rw [x.1,y.1]; rfl
          · exact x.2
          · exact y.2
          · simp only [clean_cons] at c
            exact c.2.2

end LocalAlignmentRegions
