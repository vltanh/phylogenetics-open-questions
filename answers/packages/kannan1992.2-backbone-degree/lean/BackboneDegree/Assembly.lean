module
public import BackboneDegree.Keys
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem assembled (hn : 3 ≤ n) (hL : Laminar (backbone C o))
    (hA : ∀ a ∈ backbone C o, Allowed C a)
    (pieces : Finset (Fin n) → Shape (Finset (Fin n)))
    (hp : ∀ h ∈ backbone C o, 1 < h.card →
      treeOK LocalKey (children (backbone C o) h)
        (fun a => Allowed C (spread a)) (pieces h))
    (hs : s ∈ backbone C o) :
    ∃ t, Assembles (backbone C o) pieces s t ∧ treeOK Fin.val s (Allowed C) t := by
  induction sz : s.card using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    subst d
    by_cases he : 1 < s.card
    · have ex (a) (ha : a ∈ children (backbone C o) s) :=
        ih _ (card_lt_card (child_sub ha).2) (child_sub ha).1 rfl
      have : Nonempty (Shape (Fin n)) := ⟨.tip o⟩
      choose! f hf using ex
      have ht := assemble _ f (child_parts hn hL s) (hp s hs he) (fun a ha => (hf a ha).2)
      rw [child_union hs he] at ht
      exact ⟨_,.branch _ hs he f (fun a ha => (hf a ha).1),ht⟩
    obtain ⟨x,hx⟩ := base_ne hn hs
    have hx' := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => card_le_one.mp (Nat.le_of_not_gt he) _ hy _ hx⟩
    subst s
    exact ⟨_,.leaf _,tip_ok (hA _ hs)⟩

theorem assemble_witness {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a)
    (pieces : Finset (Fin n) → Shape (Finset (Fin n)))
    (hp : ∀ h ∈ backbone C o, 1 < h.card →
      Topology LocalKey (children (backbone C o) h) (pieces h) ∧
      ∀ a ∈ (pieces h).clades, Allowed C (a.biUnion id)) :
    ∃ t, Assembles (backbone C o) pieces (Finset.univ.erase o) t ∧
      Topology Fin.val (Finset.univ.erase o) t ∧ ∀ j, Convex (C j) o t := by
  obtain ⟨t,h,ht,hc⟩ := assembled hn hL hA pieces hp (away_mem C o)
  exact ⟨t,h,ht,(all_edges ht).mpr hc⟩

theorem Parts.respects (hd : Parts D) (hn : 1 < D.card) (hs : s ⊆ spread D)
    (hl : ∀ u ∈ D, nested u s) (hr : ∀ u ∈ D, nested u (spread D \ s)) :
    ∃ E ⊆ D, spread E = s := by
  let E := D.filter fun a => a ⊆ s
  refine ⟨E,filter_subset _ _,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ha).2 xa
  intro hx
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (hs hx)
  by_cases h : a ⊆ s
  · exact in_spread (mem_filter.mpr ⟨ha,h⟩) xa
  obtain ⟨y,ya,ys⟩ := not_subset.mp h
  have lt : s ⊆ a := ((hl a ha).resolve_left h).resolve_right
    (fun dis => disjoint_left.mp dis xa hx)
  have yr := mem_sdiff.mpr ⟨in_spread ha ya,ys⟩
  have rt : spread D \ s ⊆ a := ((hr a ha).resolve_left
    (fun sub => (mem_sdiff.mp (sub xa)).2 hx)).resolve_right
    (fun dis => disjoint_left.mp dis ya yr)
  have eq : D = {a} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨ha,fun b hb => ?_⟩
    obtain ⟨z,hz⟩ := hd.ne b hb
    have za : z ∈ a := by
      by_cases zs : z ∈ s
      · exact lt zs
      exact rt (mem_sdiff.mpr ⟨in_spread hb hz,zs⟩)
    by_contra ne
    exact disjoint_left.mp (hd.separate b hb a ha ne) hz za
  rw [eq,card_singleton] at hn
  omega

end BackboneDegree
