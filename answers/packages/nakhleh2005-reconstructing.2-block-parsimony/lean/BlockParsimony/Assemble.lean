module

public import BlockParsimony.Forest

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I R C : Type} {g : Net V} {vs : List V}
variable {p : Plan V R C} {fixed held : V → Prop} [Fintype I] [Nonempty A]

theorem forest_words (ho : (insideNet g vs).Ordered vs) (h : exposed g vs held)
    (w : I → ℕ) (s : Switch V) (X : V → I → A) :
    ∃ Y, agrees held X Y ∧
      energy g (distance w) vs.toFinset s Y ≤
      ∑ i, w i * forest g vs s held (fun v => X v i) := by
  choose y hy hc using fun i =>
    (forest_exact ho h (fun v => X v i) s _).mp le_rfl
  refine ⟨fun v i => y i v,fun v hv => funext fun i => hy i v hv,?_⟩
  rw [split_energy]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hc i)

omit [Nonempty A] in
theorem encoded_energy (g : Net V) (d : A → A → ℕ) (vs : List V)
    (s : Switch V) (X : V → A) :
    let part : Piece V := ⟨vs,g.sink⟩
    energy g d vs.toFinset (part.decode g (part.code g s)) X = energy g d vs.toFinset s X := by
  intro part
  refine sum_congr rfl fun u hu => ?_
  unfold arc
  rw [selected (g:=g) (p:=part) (List.mem_toFinset.mp hu) s]

theorem zone_lower (ho : (insideNet g vs).Ordered vs) (h : exposed g vs held)
    (w : I → ℕ) (s : Switch V) (X Y : V → I → A) (ha : agrees held X Y) :
    zoneBill g vs w held X ≤ energy g (distance w) vs.toFinset s Y := by
  let part : Piece V := ⟨vs,g.sink⟩
  refine (mn_le _ (part.code g s)).trans ?_
  rw [← encoded_energy g _ vs s Y, split_energy]
  refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  exact (forest_exact ho h _ _ _).mpr ⟨_,fun v hv => congrFun (ha v hv) i,le_rfl⟩

theorem zone_attain (ho : (insideNet g vs).Ordered vs) (h : exposed g vs held)
    (w : I → ℕ) (X : V → I → A) :
    ∃ s Y, agrees held X Y ∧ energy g (distance w) vs.toFinset s Y = zoneBill g vs w held X := by
  let part : Piece V := ⟨vs,g.sink⟩
  obtain ⟨z,hz⟩ := attain fun z => ∑ i, w i *
    forest g vs (part.decode g z) held (fun v => X v i)
  obtain ⟨Y,ha,hc⟩ := forest_words ho h w (part.decode g z) X
  exact ⟨_,Y,ha,Nat.le_antisymm (hc.trans hz.le) (zone_lower ho h w _ _ _ ha)⟩

omit [Fintype I] [Nonempty A] in
theorem assemble (hs : p.sealed g vs.toFinset) (r : R)
    (d : A → A → ℕ) (s : C → Switch V) (X : V → A) (Y : C → V → A)
    (ha : ∀ c, pinned p fixed r X (Y c)) (c : C) :
    energy g d (group vs.toFinset (p.zone r) c)
      (fun v => s (p.zone r v) v) (fun v => Y (p.zone r v) v) =
    energy g d (group vs.toFinset (p.zone r) c) (s c) (Y c) := by
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hv,he⟩ := mem_filter.mp hu
  simp only [arc,he]
  by_cases hp : g.parent u (s c u) = g.sink
  · simp [hp]
  rcases hs r _ hv _ hp with hh|hh
  · rw [hh,he]
  · rw [←ha _ _ (Or.inr hh),←ha c _ (Or.inr hh)]

theorem solve_shift (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (r : R) (X : V → I → A) :
    ∃ s Y, simultaneous g p vs fixed w X r s Y := by
  choose s Y ha hc using fun c =>
    zone_attain (cell_order ho p r c) (cell_closed ho hs fixed r c) w X
  refine ⟨fun v => s (p.zone r v) v, fun v => Y (p.zone r v) v,
    (fun v hv => ha _ v hv),?_⟩
  intro c
  rw [assemble (fixed:=fixed) hs r _ s X Y ha c]
  rw [← cell_vertices]
  exact hc c

omit [Nonempty A] in
theorem local_global [Fintype C] {d : A → A → ℕ} {S : Finset V}
    {s : Switch V} {x : V → A} (h : stationary p g d S fixed s x) :
    stable p g d S fixed s x := by
  intro r t y hy
  rw [←regroup _ (p.zone r) _ _ s,←regroup _ (p.zone r) _ _ t]
  exact sum_le_sum fun c _ => h r c _ _ hy

theorem exact_shift (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) {X Y : V → I → A} {r : R} {s : Switch V}
    (h : simultaneous g p vs fixed w X r s Y)
    (c : C) (t : Switch V) (Z : V → I → A) (hz : pinned p fixed r X Z) :
    energy g (distance w) (group vs.toFinset (p.zone r) c) s Y ≤
    energy g (distance w) (group vs.toFinset (p.zone r) c) t Z := by
  rw [h.2 c,←cell_vertices]
  exact zone_lower (cell_order ho p r c) (cell_closed ho hs fixed r c) w t X Z hz

end
end BlockParsimony
