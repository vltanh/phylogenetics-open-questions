module

public import CoopMinimumFaces.Leaves
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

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

abbrev Bit := ZMod 2
abbrev Mask (D : Type) := Set D → Bit

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

@[simp] theorem bit_double (b : Bit) : b + b = 0 := by revert b; decide

theorem bit_cancel (a b : Bit) : a+b = 0 ↔ a = b := by revert a b; decide

theorem bit_middle (a b c : Bit) : (a+b)+(b+c) = a+c := by revert a b c; decide

def dot (x y : Set D) : Bit := if x = y then 1 else 0

def pulse (M : CombinatorialMap D) (x : D) : Mask D :=
  dot (edge M x)

def manifest (M : CombinatorialMap D) : List D → Mask D
  | [] => 0
  | x :: p => pulse M x + manifest M p

theorem incident {V : Set D} (hv : V ∈ M.vertices) : x ∈ V ↔ vertex M x = V := by
  obtain ⟨y, hy, h⟩ := hv
  rw [← show vertex M y = V from h, vertex_eq]
  exact ⟨fun h => SameCycle.symm h, fun h => h.symm⟩

theorem pulse_on (hx : x ∈ M.darts) (a : D) :
    pulse M x (edge M a) = (if x = a then 1 else 0) + (if M.rev x = a then 1 else 0) := by
  by_cases h : x = a
  · subst a
    simp [pulse, dot, rev_neq hx]
  by_cases h' : M.rev x = a
  · subst a
    simp [pulse, dot, h]
  have hn : edge M x ≠ edge M a := fun e => (edge_eq.mp e.symm).elim (Ne.symm h) (Ne.symm h')
  simp [pulse,dot,h,h',hn]

variable [Finite D] {m r : Mask D} {V : Set D}

def flux (M : CombinatorialMap D) (m : Mask D) (V : Set D) : Bit :=
  ∑ x ∈ tab V, m (edge M x)

@[simp] theorem flux_add (M : CombinatorialMap D) (m r : Mask D) (V : Set D) :
    flux M (m+r) V = flux M m V + flux M r V := by simp [flux, sum_add_distrib]

@[simp] theorem flux_zero (M : CombinatorialMap D) (V : Set D) : flux M 0 V = 0 := by simp [flux]

theorem flux_pulse (hx : x ∈ M.darts) (hv : V ∈ M.vertices) :
    flux M (pulse M x) V = dot (vertex M x) V + dot (vertex M (M.rev x)) V := by
  simp only [flux, pulse_on hx, sum_add_distrib, sum_ite_eq, mem_tab, incident hv, dot]

def oddPair (M : CombinatorialMap D) (m : Mask D) (x y : D) : Prop :=
  ∀ V ∈ M.vertices, flux M m V = dot (vertex M x) V + dot (vertex M y) V

theorem walk.odd (h : walk M x p y) : oddPair M (manifest M p) x y := by
  intro V hv
  induction p generalizing x with
  | nil =>
    rw [manifest, flux_zero, vertex_eq.mpr h, bit_double]
  | cons a p ih =>
    rw [manifest, flux_add, flux_pulse h.1 hv, ih h.2.2, bit_middle, vertex_eq.mpr h.2.1]

theorem oddPair.step (h : oddPair M m x y) (ha : a ∈ M.darts) (hx : M.SameVertex x a) :
    oddPair M (pulse M a + m) (M.rev a) y := by
  intro V hv
  rw [flux_add, flux_pulse ha hv, h V hv, vertex_eq.mpr hx]
  rw [add_comm (dot (vertex M a) V), bit_middle]

end
end CoopMinimumFaces
