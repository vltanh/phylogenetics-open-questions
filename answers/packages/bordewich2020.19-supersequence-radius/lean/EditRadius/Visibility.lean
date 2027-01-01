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

private theorem near_mem {x v d : ℕ} (lo : x ≤ v+d) (hi : v ≤ x+d) : x ∈ around v d := by
  exact mem_image.mpr ⟨x+d-v, mem_range.mpr (by omega), by omega⟩

/-- In `lem:visible`, the event tag selects the corresponding segment, coordinate,
or emission key of the trial. -/
theorem view_label {W : Word} {r j : ℕ} {z : List Event} {e f : Event} (hj : j < r)
    (h : labelKeys (partitionGrid W r) j e ∩ query (partitionGrid W r) r z ⊆
      labelKeys (partitionGrid W r) j f) :
    Visible W r z (e,f) := by
  have transfer {v : Event} (hv : v ∈ z) {k : Key}
      (he : k ∈ labelKeys (partitionGrid W r) j e)
      (seen : k ∈ localView (partitionGrid W r) r v) :
      k ∈ labelKeys (partitionGrid W r) j f :=
    h (mem_inter.mpr ⟨he, mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, seen⟩⟩)
  constructor
  · intro v hv lo hi
    have key : (j,0,tile W r e) ∈ labelKeys (partitionGrid W r) j f := by
      refine transfer hv (mem_insert_self ..) (mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩)
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨_, near_mem lo hi, rfl⟩))))
    simpa [labelKeys, tile, partitionGrid] using key
  · intro v hv lo hi
    have key : (j,1,e.pos) ∈ labelKeys (partitionGrid W r) j f := by
      refine transfer hv (mem_insert_of_mem (mem_insert_self ..))
        (mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩)
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨_, near_mem lo hi, rfl⟩))))
    simpa [labelKeys] using key
  · rintro c he ⟨v, hv, hc⟩
    have key : (j,2,c) ∈ labelKeys (partitionGrid W r) j f := by
      refine transfer hv (by simpa [labelKeys] using he)
        (mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩)
      exact mem_union.mpr (.inr (mem_image.mpr ⟨c, by simp [hc], rfl⟩))
    simpa [labelKeys] using key

/-- Keys with the first tag belong to the head event. All later tags belong to the tail. -/
theorem key_head {P : Grid} {j : ℕ} {s t : List Event} {e f : Event} {K : Finset Key}
    (h : traceKeys P j (e::s) ∩ K ⊆ traceKeys P j (f::t)) :
    labelKeys P j e ∩ K ⊆ labelKeys P j f ∧
    traceKeys P (j+1) s ∩ K ⊆ traceKeys P (j+1) t := by
  obtain ⟨first, tail⟩ := (split_keys P (traceKeys P j (e::s) ∩ K) j f t).mp
    (fun _ hz _ => h hz)
  constructor
  · intro k hk
    obtain ⟨he, hK⟩ := mem_inter.mp hk
    exact first k (mem_inter.mpr ⟨mem_union.mpr (.inl he), hK⟩) (label_tag he)
  · intro k hk
    obtain ⟨hs, hK⟩ := mem_inter.mp hk
    exact tail k (mem_inter.mpr ⟨mem_union.mpr (.inr hs), hK⟩) (trace_tag hs)

end EditRadius
