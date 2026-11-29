import Mathlib

/-! Birth labels are one-based in this file. A frontier contains the endpoints
of all crossing arcs, with multiplicity. Processing a birth replaces all
occurrences of that birth by its two parents, counted just once as a pair. -/
namespace AncestralLineages
open Finset
abbrev Event := ℕ × ℕ × ℕ

def lineageStep (e : Event) (S : Finset ℕ) : Finset ℕ :=
  if e.1 ∈ S then insert e.2.1 (insert e.2.2 (S.erase e.1)) else S

def frontierStep (e : Event) (edges : Multiset ℕ) : Multiset ℕ :=
  if e.1 ∈ edges then e.2.1 ::ₘ e.2.2 ::ₘ edges.filter (· ≠ e.1) else edges

theorem distinct_step (e : Event) (edges : Multiset ℕ) :
    (frontierStep e edges).toFinset = lineageStep e edges.toFinset := by
  classical
  by_cases he : e.1 ∈ edges
  · simp [frontierStep,lineageStep,he]
    ext x; simp; tauto
  · simp [frontierStep,lineageStep,he]

def lineageSweep (events : List Event) (S : Finset ℕ) : Finset ℕ :=
  events.foldl (fun A e => lineageStep e A) S

def frontierSweep (events : List Event) (S : Multiset ℕ) : Multiset ℕ :=
  events.foldl (fun A e => frontierStep e A) S

theorem distinct_frontier (events : List Event) (L : Multiset ℕ) :
    (frontierSweep events L).toFinset = lineageSweep events L.toFinset := by
  induction events generalizing L with
  | nil => rfl
  | cons e rest ih => exact (ih _).trans (congrArg (lineageSweep rest) (distinct_step e L))

theorem lineage_increment (e : Event) (S : Finset ℕ) :
    (lineageStep e S).card ≤ S.card+1 ∧ S.card ≤ (lineageStep e S).card+1 := by
  by_cases he : e.1∈S
  · have h0 := Finset.card_erase_add_one he
    have h1 := Finset.card_insert_le e.2.2 (S.erase e.1)
    have h2 := Finset.card_insert_le e.2.1 (insert e.2.2 (S.erase e.1))
    have h3 := Finset.card_le_card
      ((Finset.subset_insert e.2.2 (S.erase e.1)).trans (Finset.subset_insert e.2.1 _))
    simp only [lineageStep,if_pos he]
    omega
  · simp [lineageStep,he]

/-- A uniform element gives two independent choices at each birth after the root. -/
abbrev Parents (j : ℕ) := (i : Fin (j-1)) → Fin (i.val+1) × Fin (i.val+1)

def parentEvents {j : ℕ} (p : Parents j) (m : ℕ) : List Event :=
  ((List.finRange (j-1)).reverse.filter (fun i => m < i.val+2)).map
    (fun i => (i.val+2,(p i).1.val+1,(p i).2.val+1))

def lines {j : ℕ} (m : ℕ) (p : Parents j) : ℕ :=
  (lineageSweep (parentEvents p m) {j}).card

theorem lines_are_distinct_ends {j : ℕ} (m : ℕ) (p : Parents j) :
    lines m p = (frontierSweep (parentEvents p m) ({j} : Multiset ℕ)).toFinset.card := by
  rw [distinct_frontier]; rfl

noncomputable def tailProb (j m : ℕ) (scale threshold : ℝ) : ℝ :=
  (Finset.univ.filter (fun p : Parents j => threshold < (lines m p:ℝ)/scale)).card /
     (Fintype.card (Parents j) : ℝ)

theorem tailProb_mem (j m : ℕ) (scale threshold : ℝ) :
    0 ≤ tailProb j m scale threshold ∧ tailProb j m scale threshold ≤ 1 := by
  unfold tailProb
  constructor
  · positivity
  · have hn : Nonempty (Parents j) := ⟨fun _ => (0,0)⟩
    have hp : (0:ℝ) < Fintype.card (Parents j) := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hp]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Parents j)) _).trans_eq Finset.card_univ

end AncestralLineages
