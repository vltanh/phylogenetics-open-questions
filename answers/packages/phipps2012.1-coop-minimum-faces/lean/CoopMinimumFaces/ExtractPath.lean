module

public import CoopMinimumFaces.Parity

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {m : Mask D}

def fee (M : CombinatorialMap D) (w : D → ℚ) (m : Mask D) (x : D) : ℚ :=
  if m (edge M x) = 0 then 0 else w x

theorem fee_same (h : edge M y ≠ edge M x) :
    fee M w (pulse M x + m) y = fee M w m y := by
  simp [fee, pulse, dot, Ne.symm h]

theorem fee_zero (x : D) : fee M w 0 x = 0 := by simp [fee]

variable [Finite D]

def bill (M : CombinatorialMap D) (w : D → ℚ) (m : Mask D) : ℚ :=
  ∑ x ∈ tab M.darts, fee M w m x

theorem bill_nonneg (hw : Lengths M w) (m : Mask D) : 0 ≤ bill M w m := by
  refine sum_nonneg fun x hx => ?_
  unfold fee
  split
  · exact le_rfl
  · exact hw.nonneg (mem_tab.mp hx)

theorem bill_change (hw : Lengths M w) (hx : x ∈ M.darts) (m : Mask D) :
    bill M w (pulse M x + m) = bill M w m +
      (if m (edge M x) = 0 then 2 * w x else -(2 * w x)) := by
  let c := if m (edge M x) = 0 then w x else -w x
  have h : ∀ y, fee M w (pulse M x + m) y =
      fee M w m y + ((if x = y then c else 0) + (if M.rev x = y then c else 0)) := by
    intro y
    by_cases h : x = y
    · subst y
      rcases bit_cases (m (edge M x)) with e | e <;>
        simp [c, fee, pulse, dot, rev_neq hx, e]
    by_cases hr : M.rev x = y
    · subst y
      rcases bit_cases (m (edge M x)) with e | e <;>
        simp [c, fee, pulse, dot, hw.rev hx, h, e]
    have he : edge M y ≠ edge M x := fun e =>
      (edge_eq.mp e).elim (Ne.symm h) (Ne.symm hr)
    simp [fee_same he, h, hr]
  simp only [bill, h, sum_add_distrib, sum_ite_eq, mem_tab, hx, rev_active hx, ↓reduceIte]
  unfold c
  split <;> ring

theorem walk.bill_bound (hp : walk M x p y) (hw : Lengths M w) :
    bill M w (manifest M p) ≤ 2 * total w p := by
  induction p generalizing x with
  | nil => simp [bill, manifest, fee_zero]
  | cons a p ih =>
    have hh := ih hp.2.2
    have ha := hw.nonneg hp.1
    rw [manifest, bill_change hw hp.1, total_cons]
    split <;> linarith

def openDarts (M : CombinatorialMap D) (m : Mask D) :=
  (tab M.darts).filter (fun a => m (edge M a) ≠ 0)

theorem fewer (hx : x ∈ M.darts) (h : m (edge M x) ≠ 0) :
    (openDarts M (pulse M x + m)).card < (openDarts M m).card := by
  have hn : (pulse M x + m) (edge M x) = 0 := by
    have e := (bit_cases _).resolve_left h
    simp [pulse, dot, e]
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨hy,h'⟩ := mem_filter.mp hy
    have e : edge M x ≠ edge M y := by intro eq; exact h' (eq ▸ hn)
    exact mem_filter.mpr ⟨hy, by simpa [pulse, dot, e] using h'⟩
  · intro h'
    exact (mem_filter.mp (h' (show x ∈ openDarts M m from
      mem_filter.mpr ⟨mem_tab.mpr hx, h⟩))).2 hn

theorem oddPair.extract {x : D} {m : Mask D} (hw : Lengths M w) (hx : x ∈ M.darts) (hy : y ∈ M.darts)
    (h : oddPair M m x y) : ∃ p, walk M x p y ∧ 2 * total w p ≤ bill M w m := by
  by_cases he : M.SameVertex x y
  · exact ⟨[], he, by simpa using bill_nonneg hw m⟩
  have pos : flux M m (vertex M x) ≠ 0 := by
    rw [h _ (class_mem hx)]
    have he' : vertex M y ≠ vertex M x := fun e => he (vertex_eq.mp e.symm)
    simp [dot, he']
  obtain ⟨a,ha,e⟩ := exists_ne_zero_of_sum_ne_zero pos
  have same : M.SameVertex x a := mem_tab.mp ha
  have live := own_active hx same
  have drop := fewer live e
  obtain ⟨p, hp, b⟩ := oddPair.extract hw (rev_active live) hy (h.step live same)
  refine ⟨a :: p, ⟨live, same, hp⟩, ?_⟩
  rw [bill_change hw live, ite_eq_right e] at b
  rw [total_cons]
  linarith
termination_by (openDarts M m).card

end
end CoopMinimumFaces
