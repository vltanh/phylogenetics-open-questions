module

public import NetworkNodalBounds.Model
public import Mathlib.Tactic.DeriveFintype

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

structure Program (n : ℕ) where
  root : Fin n
  born : Fin n → Fin n
  feed : Fin n → Fin n → Bool
  deriving Fintype

namespace Program
variable {n : ℕ}

def Legal (p : Program n) :=
  (p.born p.root).val = 0 ∧
    (∀ i j, p.feed i j = true → p.born i < p.born j) ∧
    (∀ j, j ≠ p.root → ∃ i, p.feed i j = true)

def branch (p : Program n) (i : Fin n) (t : ℕ) :=
  ∃ j, p.feed i j = true ∧ (p.born j).val = t

def merge (p : Program n) (j : Fin n) :=
  ∃ i k, p.feed i j = true ∧ p.feed k j = true ∧ i ≠ k

def live (p : Program n) (x : Fin n × Fin (n+1)) :=
  x.2.val = n ∨ p.branch x.1 x.2.val ∨ (p.merge x.1 ∧ (p.born x.1).val = x.2.val)

end Program

abbrev Plan (n : ℕ) := {p : Program n // p.Legal}

namespace Plan
variable {n : ℕ} (p : Plan n)

abbrev Port (p : Plan n) := {x : Fin n × Fin (n+1) // p.val.live x}
abbrev line (x : p.Port) := x.val.1
abbrev tick (x : p.Port) := x.val.2.val

def tip (i : Fin n) : p.Port := ⟨(i,Fin.last _),Or.inl rfl⟩

def start (x : p.Port) : Prop := ∀ y : p.Port, p.line y = p.line x → p.tick x ≤ p.tick y

def along (x y : p.Port) : Prop :=
  p.line x = p.line y ∧ p.tick x < p.tick y ∧
    ∀ z : p.Port, p.line z = p.line x → p.tick x < p.tick z → p.tick y ≤ p.tick z

def cross (x y : p.Port) : Prop :=
  p.val.feed (p.line x) (p.line y) = true ∧
    (p.val.born (p.line y)).val = p.tick x ∧ p.start y

def link (x y : p.Port) : Prop := p.along x y ∨ p.cross x y

def row (i : Fin n) := (@univ p.Port inferInstance).filter (fun x => p.line x = i)

theorem exists_start (i : Fin n) : ∃ x : p.Port, p.line x = i ∧ p.start x := by
  obtain ⟨x,hx,hm⟩ := exists_min_image (p.row i) p.tick
    ⟨p.tip i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he := (mem_filter.mp hx).2
  exact ⟨x,he,fun y hy => hm _ (mem_filter.mpr ⟨mem_univ _,hy.trans he⟩)⟩

def head (i : Fin n) : p.Port := (p.exists_start i).choose

abbrev net : Network n where
  Vertex := p.Port
  verticesFinite := inferInstance
  arc x y := decide (p.link x y)
  root := p.head p.val.root
  label := p.tip

end Plan

end NetworkNodalBoundsChallenge
