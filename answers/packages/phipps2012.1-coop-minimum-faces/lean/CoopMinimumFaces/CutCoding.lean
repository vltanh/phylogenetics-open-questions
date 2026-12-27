module

public import CoopMinimumFaces.Interval
public import CoopMinimumFaces.Sides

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

variable {g : PlaneMap} {i j k : Fin n} {c : Mask D} {u : Finset ℕ}

theorem two_darts (l : List WeightedEdge) (f : WeightedEdge → ℚ) :
    ∑ i ∈ range (2*l.length), f (l[i/2]?.getD ⟨0,0,0⟩) = 2 * total f l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.length_cons, show 2*(l.length+1) = 2+2*l.length by omega, sum_range_add]
    have h : ∀ i : ℕ, (2+i)/2 = i/2 + 1 := by intro i;omega
    simp only [h, List.getElem?_cons_succ, total_cons, sum_range_succ, sum_range_zero, zero_add]
    rw [ih]
    change f e + f e + 2 * total f l = _
    ring

theorem dart_charge (g : PlaneMap) (u : Finset ℕ) (d : ℕ) :
    edgeCharge u (edgeAt g d) =
      if ((if source g d ∈ u then 1 else 0) + (if source g (twin d) ∈ u then 1 else 0) : Bit) = 0
        then 0 else (edgeAt g d).weight := by
  unfold source
  simp only [edgeAt_twin, bit_cancel]
  obtain ⟨k, rfl | rfl⟩ := dart_parity d
  · rw [twin_left, ite_eq_left (by omega : (2*k)%2=0), ite_eq_right (by omega : (2*k+1)%2 ≠ 0)]
    by_cases h : (edgeAt g (2*k)).left ∈ u <;> by_cases h' : (edgeAt g (2*k)).right ∈ u <;>
      simp [edgeCharge, h, h']
  · rw [twin_right, ite_eq_right (by omega : (2*k+1)%2 ≠ 0), ite_eq_left (by omega : (2*k)%2=0)]
    by_cases h : (edgeAt g (2*k+1)).left ∈ u <;> by_cases h' : (edgeAt g (2*k+1)).right ∈ u <;>
      simp [edgeCharge, h, h']

theorem interval_index (h : g.terminals.Nodup) (hn : g.terminals.length = n) :
    taxon g k.val ∈ gapInterval g i.val j.val ↔ i.val ≤ k.val ∧ k.val < j.val := by
  have hk : k.val < g.terminals.length := by omega
  rw [taxon, List.getElem?_eq_getElem hk, Option.getD_some, gapInterval, List.mem_toFinset,
    List.mem_take_iff_getElem]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [List.getElem_drop, h.getElem_inj_iff] at he
    omega
  · rintro ⟨hi,hj⟩
    refine ⟨k.val-i.val, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop, h.getElem_inj_iff]
    omega

namespace Coding

variable [Finite D] (C : Coding M g)

def represents (u : Finset ℕ) (c : Mask D) :=
  ∀ x ∈ M.darts, c (vertex M x) = if C.name x ∈ u then 1 else 0

theorem color_for (u : Finset ℕ) : ∃ c, C.represents u c := by
  let c := fun V : Set D => if ∃ x ∈ M.darts, vertex M x = V ∧ C.name x ∈ u then (1:Bit) else 0
  refine ⟨c, fun x hx => ?_⟩
  have e : (∃ y ∈ M.darts, vertex M y = vertex M x ∧ C.name y ∈ u) ↔ C.name x ∈ u := by
    constructor
    · rintro ⟨y, hy, e, h⟩
      rw [← (C.name_eq hy hx).mpr (vertex_eq.mp e)]
      exact h
    · exact fun h => ⟨x,hx,rfl,h⟩
  simp only [c,e]

theorem side_for (c : Mask D) : ∃ u ⊆ g.vertices, C.represents u c := by
  let u := g.vertices.filter fun v => ∃ x ∈ M.darts, C.name x = v ∧ c (vertex M x) = 1
  refine ⟨u, filter_subset _ _, fun x hx => ?_⟩
  have e : C.name x ∈ u ↔ c (vertex M x) = 1 := by
    constructor
    · intro h
      obtain ⟨_, y, hy, e, h'⟩ := mem_filter.mp h
      rw [← vertex_eq.mpr ((C.name_eq hy hx).mp e)]
      exact h'
    · exact fun h => mem_filter.mpr ⟨C.name_mem hx,x,hx,rfl,h⟩
  rcases bit_cases (c (vertex M x)) with h | h <;> simp [e,h]

theorem toll_cost (rec : C.records t w) (h : C.represents u c) :
    toll M w c = 2 * cutCost g u := by
  rw [toll, bill, cut_eq_total, ← two_darts]
  refine sum_bij (fun x _ => C.code x) (fun x hx => C.index_mem (mem_tab.mp hx))
    (fun _ hx _ hy => C.index.injOn (mem_tab.mp hx) (mem_tab.mp hy)) ?_ ?_
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := C.index.surjOn hd
    exact ⟨x, mem_tab.mpr hx, rfl⟩
  · intro x hx
    have h' := mem_tab.mp hx
    change fee M w (gradient M c) x = edgeCharge u (edgeAt g (C.code x))
    rw [fee, gradient_edge _ _ h', h _ h', h _ (rev_active h'), dart_charge, ← rec.2 _ h']
    simp only [name, C.opposite x h', weight]
    congr

theorem represents_iff (rec : C.records t w) (L : Layout M w t) (hu : u ⊆ g.vertices)
    (h : C.represents u c) :
    feasibleSide g (gapInterval g i.val j.val) u ↔ marksBand M t i j c := by
  have nd : g.terminals.Nodup := rec.1.symm ▸ List.nodup_ofFn.mpr (C.names_injective L)
  have cond : ∀ k, C.name (t k) ∈ u ↔ c (vertex M (t k)) = 1 := by
    intro k
    rw [h _ (L.live k)]
    simp
  have gap : ∀ k, C.name (t k) ∈ gapInterval g i.val j.val ↔ band i j k = 1 := by
    intro k
    rw [← rec.at_index k, interval_index nd rec.size, band]
    simp
  have mem : ∀ k, C.name (t k) ∈ g.terminals.toFinset := by
    intro k
    rw [List.mem_toFinset, rec.1]
    exact List.mem_ofFn.mpr ⟨k,rfl⟩
  constructor
  · rintro ⟨_,e⟩ k
    have eq : c (vertex M (t k)) = 1 ↔ band i j k = 1 := by
      rw [← cond, ← gap, ← e, mem_inter, and_iff_left (mem k)]
    rcases bit_cases (c (vertex M (t k))) with h1 | h1 <;>
      rcases bit_cases (band i j k) with h2 | h2 <;> simp_all
  · intro hc
    refine ⟨hu, ?_⟩
    ext v
    by_cases hv : v ∈ g.terminals.toFinset
    · rw [List.mem_toFinset, rec.1, List.mem_ofFn] at hv
      obtain ⟨k, rfl⟩ := hv
      change C.name (t k) ∈ _ ↔ C.name (t k) ∈ _
      rw [mem_inter, and_iff_left (mem k), cond, gap, hc k]
    · have hs : v ∉ gapInterval g i.val j.val := by
        intro he
        exact hv (List.mem_toFinset.mpr (List.mem_of_mem_drop
          (List.mem_of_mem_take (List.mem_toFinset.mp he))))
      simp [hv,hs]

end Coding

variable [Finite D]

theorem Coding.cut_iff (C : Coding M g) (rec : C.records t w) (L : Layout M w t) :
    cutRealizes g d ↔ gapModel M w t d := by
  unfold cutRealizes
  rw [rec.size]
  constructor
  · intro h i j lt
    obtain ⟨u, hu, eu⟩ := h _ i.isLt _ j.isLt lt
    obtain ⟨c, hc⟩ := C.color_for u
    refine ⟨⟨c, (C.represents_iff rec L hu.1.1 hc).mp hu.1,
      by rw [C.toll_cost rec hc, eu]⟩, ?_⟩
    intro z hz
    obtain ⟨v, hv, hrep⟩ := C.side_for z
    rw [C.toll_cost rec hrep, ← eu]
    have := hu.2 _ ((C.represents_iff rec L hv hrep).mpr hz)
    linarith
  · intro h i hi j hj lt
    obtain ⟨⟨c, hc, ec⟩, hm⟩ := h ⟨i,hi⟩ ⟨j,hj⟩ lt
    obtain ⟨u, hu, hrep⟩ := C.side_for c
    rw [C.toll_cost rec hrep] at ec
    refine ⟨u, ⟨(C.represents_iff rec L hu hrep).mpr hc, ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨z, hz⟩ := C.color_for v
      have := hm _ ((C.represents_iff rec L hv.1 hz).mp hv)
      rw [C.toll_cost rec hz] at this
      linarith
    · exact mul_left_cancel₀ (by decide : (2:ℚ) ≠ 0) ec

theorem gapModel.reflect (h : gapModel M w t d) :
    gapModel (mirror M) w (⇑(M.rot⁻¹) ∘ t) d := by
  have ht : ∀ c, toll (mirror M) w c = toll M w c := by
    intro c
    simp only [toll, bill, fee, edge, mirror_darts, mirror_rev, gradient, mirror_vertex]
    apply sum_congr rfl
    intro x _
    congr
  simpa only [gapModel, minimumBand, marksBand, Function.comp_apply, mirror_vertex, inv_vertex, ht]
    using h

end
end CoopMinimumFaces
