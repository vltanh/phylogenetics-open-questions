module

public import Fragmentation.Schedule
public import Fragmentation.SizeDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem Fits.append {L R : Axes} {b c : Counts} (h : Fits L b) (h' : Fits R c) :
    Fits (L ++ R) (b ++ c) := by
  induction h with
  | nil => exact h'
  | cons ha _ ih => exact .cons ha ih

theorem Fits.sum {L : Axes} {b : Counts} (h : Fits L b) : capacity L ≤ b.sum := by
  induction h with
  | nil => exact le_rfl
  | cons ha _ ih => exact Nat.add_le_add ha ih

theorem Fits.swap {L : Axes} {b : Counts} (h : Fits L b) (n : ℕ) :
    Fits (swapAt n L) (swapAt n b) := by
  induction n generalizing L b with
  | zero =>
      cases h with
      | nil => exact .nil
      | cons ha h =>
          cases h with
          | nil => exact .cons ha .nil
          | cons hc h => exact .cons hc (.cons ha h)
  | succ n ih =>
      cases h with
      | nil => exact .nil
      | cons ha h => exact .cons ha (ih h)

theorem Fits.fuse {L : Axes} {b : Counts} (h : Fits L b) (n : ℕ) :
    Fits (fuseAt n L) (glueCountsAt n b) := by
  induction n generalizing L b with
  | zero =>
      cases h with
      | nil => exact .nil
      | cons ha h =>
          cases h with
          | nil => exact .cons ha .nil
          | cons hc h => exact .cons (Nat.add_le_add ha hc) h
  | succ n ih =>
      cases h with
      | nil => exact .nil
      | cons ha h => exact .cons ha (ih h)

theorem Fits.plan {L : Axes} {b : Counts} (h : Fits L b) (plan : AssemblyPlan) :
    Fits (axesPlan plan L) (assembleCounts plan b) := by
  induction plan generalizing L b with
  | nil => exact h
  | cons op plan ih =>
      cases op with
      | swap n => exact ih (Fits.swap h n)
      | glue n => exact ih (Fits.fuse h n)

theorem Fits.step {L : Axes} {b : Counts} (h : Fits L b) (x y : ℝ) :
    Fits (L.map (fun A => A.step x y)) b := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha ih

theorem Fits.box_subset {L : Axes} {b : Counts} (h : Fits L b) :
    box L ⊆ box (b.map dirac) := by
  induction h with
  | nil => exact List.Subset.refl _
  | cons ha _ ih =>
      intro r hr
      cases r with
      | nil => simp [box] at hr
      | cons a r =>
          obtain ⟨hp,hc,hr⟩ := box_cons.mp hr
          exact box_cons.mpr ⟨hp, hc.trans ha, ih hr⟩

theorem Fits.point {L : Axes} {b r : Counts} (h : Fits L b) (hr : r ∈ box L) :
    Fits (r.map dirac) b := by
  induction h generalizing r with
  | nil =>
      simp [box] at hr
      subst r
      exact .nil
  | cons ha _ ih =>
      cases r with
      | nil => simp [box] at hr
      | cons a r =>
          obtain ⟨_,hc,hr⟩ := box_cons.mp hr
          exact .cons (hc.trans ha) (ih hr)

/-- `lemma:box` Every row stays in its original component capacities. -/
theorem schedule_fits (P : Schedule) : ∀ z ∈ P.rows, Fits z.2 P.bounds := by
  induction P with
  | seed F =>
      intro z hz
      simp only [Schedule.rows, List.mem_singleton] at hz
      subst z
      simp only [Schedule.bounds]
      induction (counts F) with
      | nil => exact .nil
      | cons _ _ ih => exact .cons le_rfl ih
  | branch n c P ih =>
      intro z hz
      simp only [Schedule.rows, advance, gridRows, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨u,hu,v,⟨i,_,j,_,rfl⟩,rfl⟩ := hz
      exact (ih u hu).step _ _
  | join plan P Q ihP ihQ =>
      intro z hz
      simp only [Schedule.rows, combine, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨u,hu,v,hv,rfl⟩ := hz
      exact ((ihP u hu).append (ihQ v hv)).plan plan
  | cut P ih =>
      intro z hz
      simp only [Schedule.rows, pack, List.mem_map, mem_keys] at hz
      obtain ⟨r,⟨u,hu,hr⟩,rfl⟩ := hz
      exact (ih u hu).point hr

end Fragmentation
