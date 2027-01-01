module

public import EditRadius.Layer
public import EditRadius.Address

@[expose] public noncomputable section

namespace EditRadius

open Finset

abbrev Duo := Event × Event

def tile (W : Word) (r : ℕ) (e : Event) := seg W r e.pos

structure Visible (W : Word) (r : ℕ) (z : List Event) (d : Duo) : Prop where
  group : ∀ e ∈ z, tile W r d.1 ≤ tile W r e + 2*G r →
    tile W r e ≤ tile W r d.1 + 2*G r → tile W r d.1 = tile W r d.2
  coord : ∀ e ∈ z, d.1.pos ≤ e.pos + 4*H r →
    e.pos ≤ d.1.pos + 4*H r → d.1.pos = d.2.pos
  symbol : ∀ c, d.1.emit = some c → (∃ v ∈ z, v.emit = some c) → d.2.emit = some c

def sameMark (W : Word) (r : ℕ) (d : Duo) :=
  ∃ x y, shape (partitionGrid W r) r W x d.1 = shape (partitionGrid W r) r W y d.2

theorem view_label {W : Word} {r j : ℕ} {z : List Event} {e f : Event} (hj : j < r)
    (h : labelKeys (partitionGrid W r) j e ∩ query (partitionGrid W r) r z ⊆
      labelKeys (partitionGrid W r) j f) :
    Visible W r z (e,f) := by
  sorry

theorem key_head {P : Grid} {j : ℕ} {s t : List Event} {e f : Event} {K : Finset Key}
    (h : traceKeys P j (e::s) ∩ K ⊆ traceKeys P j (f::t)) :
    labelKeys P j e ∩ K ⊆ labelKeys P j f ∧
    traceKeys P (j+1) s ∩ K ⊆ traceKeys P (j+1) t := by
  sorry

end EditRadius
