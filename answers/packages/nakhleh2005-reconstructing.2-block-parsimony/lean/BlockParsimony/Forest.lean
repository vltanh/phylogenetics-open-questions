module

public import BlockParsimony.Zones
public import BlockParsimony.Shift

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B R C : Type} {g : Net V} {vs : List V}
variable {s t : Switch V} {x y : V → A} {p : Plan V R C}
variable {fixed held : V → Prop}

theorem Net.Ordered.subset (h : g.Ordered vs) (q : V → Bool)
    (l : List V) (hl : ∀ u ∈ vs, u ∈ l → q u = true)
    (hs : g.sink ∉ l) :
    (insideNet g l).Ordered (vs.filter q) := by
  induction vs with
  | nil => simp [Net.Ordered]
  | cons u vs ih =>
    rw [Net.Ordered] at h
    have ht := ih h.2.2.2 (fun w hw => hl _ (List.mem_cons_of_mem _ hw))
    rw [List.filter_cons]
    split
    · rw [Net.Ordered]
      refine ⟨h.1,fun e => h.2.1 (List.mem_filter.mp e).1,?_,ht⟩
      intro b
      simp only [insideNet]
      by_cases hp : g.parent u b ∈ l
      · rw [ite_eq_left hp]
        have he := (h.2.2.1 b).resolve_right (fun e => hs (e ▸ hp))
        exact Or.inl (List.mem_filter.mpr ⟨he,hl _ (List.mem_cons_of_mem u he) hp⟩)
      · exact Or.inr (ite_eq_right hp)
    · exact ht

theorem mem_cell {v : V} {r : R} {c : C} :
    v ∈ cell p vs r c ↔ v ∈ vs ∧ p.zone r v = c := by simp [cell]

theorem cell_vertices (p : Plan V R C) (vs : List V) (r : R) (c : C) :
    (cell p vs r c).toFinset = group vs.toFinset (p.zone r) c := by
  ext
  simp [mem_cell,group]

theorem cell_order (ho : g.Ordered vs) (p : Plan V R C) (r : R) (c : C) :
    (insideNet g (cell p vs r c)).Ordered (cell p vs r c) := by
  refine ho.subset _ _ ?_ (fun h => ho.free (mem_cell.mp h).1)
  intro u _ hu
  exact (List.mem_filter.mp hu).2

theorem cell_closed (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (fixed : V → Prop) (r : R) (c : C) :
    exposed g (cell p vs r c) (frozenData p fixed r) := by
  intro u hu b hb
  obtain ⟨hv,he⟩ := mem_cell.mp hu
  rcases hs r _ (List.mem_toFinset.mpr hv) b hb with h|h
  · exact Or.inl (mem_cell.mpr ⟨pinned_parent ho hv hb,h.trans he⟩)
  · exact Or.inr (Or.inr h)

theorem site_charge (h : exposed g vs held) (hy : agrees held x y)
    (s : Switch V) (u : V) (hu : u ∈ vs) :
    externalPrice g vs s x u (y u) +
      arc (insideNet g vs) mismatch s y u = arc g mismatch s y u := by
  by_cases he : g.parent u (s u) = g.sink
  · simp [arc,insideNet,externalPrice,he]
  by_cases hi : g.parent u (s u) ∈ vs
  · simp [arc,insideNet,externalPrice,hi]
  have hxy := hy _ ((h u hu (s u) he).resolve_left hi)
  simp [externalPrice,insideNet,arc,hi,he,hxy]

theorem forest_bill (h : exposed g vs held)
    (ho : (insideNet g vs).Ordered vs) (hy : agrees held x y) (s : Switch V) :
    bill (insideNet g vs) mismatch vs (terminalPrice g vs s held x) s y =
      energy g mismatch vs.toFinset s y := by
  unfold bill
  rw [show terminalPrice g vs s held x (insideNet g vs).sink (y (insideNet g vs).sink) = 0
    from by simp [terminalPrice,insideNet],zero_add]
  refine sum_congr rfl fun u hu => ?_
  replace hu := List.mem_toFinset.mp hu
  have he : u ≠ g.sink := fun e => ho.free (e ▸ hu)
  have hf : ¬ (held u ∧ y u ≠ x u) := fun h' => h'.2 (hy _ h'.1).symm
  unfold terminalPrice
  rw [ite_eq_right he,ite_eq_right hf,add_zero]
  exact site_charge h hy s _ hu

theorem cheap_forest (ho : (insideNet g vs).Ordered vs)
    (x : V → A) (s : Switch V) (held : V → Prop) :
    ∃ y, agrees held x y ∧
      bill (insideNet g vs) mismatch vs (terminalPrice g vs s held x) s y =
      mn (bill (insideNet g vs) mismatch vs (terminalPrice g vs s held x) s) := by
  let q := terminalPrice g vs s held x
  let G := insideNet g vs
  let : Nonempty (V → A) := ⟨x⟩
  obtain ⟨y,hy⟩ := attain (bill G mismatch vs q s)
  have hx : bill G mismatch vs q s x ≤ vs.toFinset.card := by
    have hz : q G.sink (x G.sink) = 0 := by simp [q,G,terminalPrice,insideNet]
    rw [bill,hz,zero_add]
    have he (v) (hv : v ∈ vs.toFinset) :
        q v (x v) + arc G mismatch s x v ≤ 1 := by
      have hu : v ≠ g.sink := fun e => ho.free (e ▸ List.mem_toFinset.mp hv)
      by_cases hp : g.parent v (s v) ∈ vs
      · simpa [q,terminalPrice,hu,externalPrice,hp] using arc_le_one G v s x
      · simp [q,terminalPrice,hu,externalPrice,hp,G,arc,insideNet,mismatch]
        split
        · omega
        · exact bit_le _
    simpa using sum_le_sum he
  have eq : ∀ v ∈ vs, held v → y v = x v := by
    intro v hv hf
    by_contra hn
    have hv' : v ≠ g.sink := fun e => ho.free (e ▸ hv)
    have lower := single_le_sum
      (f:=fun u => q u (y u) + arc G mismatch s y u) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hv)
    have ub := hy.le.trans ((mn_le _ x).trans hx)
    unfold bill at ub
    have hq : q v (y v) = externalPrice g vs s x v (y v) + (vs.toFinset.card+1) := by
      simp [q,terminalPrice,hv',hf,hn]
    rw [hq] at lower
    omega
  let z := fun v => if v ∈ vs then y v else x v
  refine ⟨z,?_,?_⟩
  · intro v hv
    by_cases h : v ∈ vs <;> simp [z,h]
    exact (eq v h hv).symm
  · change bill G mismatch vs q s z = mn (bill G mismatch vs q s)
    rw [← hy,bill,bill]
    have hz (a : A) : q G.sink a = 0 := by simp [q,G,terminalPrice,insideNet]
    rw [hz,hz]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    replace hu := List.mem_toFinset.mp hu
    by_cases he : G.parent u (s u) = G.sink
    · simp [arc,he,z,hu]
    have hp : G.parent u (s u) ∈ vs := pinned_parent ho hu he
    simp [arc,z,hu,hp]

variable [Nonempty A]

theorem forest_min (ho : (insideNet g vs).Ordered vs)
    (x : V → A) (s : Switch V) (held : V → Prop) :
    forest g vs s held x = mn (bill (insideNet g vs) mismatch vs (terminalPrice g vs s held x) s) := by
  have h := peel_exact (l:=vs) (vs:=[]) (m:=simple) (d:=mismatch)
    (g:=insideNet g vs) (fun _ _ => rfl) (by simpa)
    (terminalPrice g vs s held x) s
  rw [List.append_nil] at h
  rw [← h]
  unfold forest
  apply Nat.le_antisymm
  · refine le_mn fun y => ?_
    simp only [bill,List.toFinset_nil,sum_empty,add_zero]
    exact mn_le _ (y _)
  · refine le_mn fun a => (mn_le _ (fun _ => a)).trans ?_
    simp [bill,insideNet]

theorem forest_exact (ho : (insideNet g vs).Ordered vs)
    (h : exposed g vs held) (x : V → A) (s : Switch V) (K : ℕ) :
    forest g vs s held x ≤ K ↔
      ∃ y, agrees held x y ∧ energy g mismatch vs.toFinset s y ≤ K := by
  rw [forest_min ho]
  constructor
  · intro hk
    obtain ⟨y,hy,he⟩ := cheap_forest ho x s held
    rw [forest_bill h ho hy] at he
    exact ⟨y,hy,he.le.trans hk⟩
  · rintro ⟨y,hy,hk⟩
    exact (mn_le _ y).trans ((forest_bill h ho hy s).le.trans hk)

end
end BlockParsimony
