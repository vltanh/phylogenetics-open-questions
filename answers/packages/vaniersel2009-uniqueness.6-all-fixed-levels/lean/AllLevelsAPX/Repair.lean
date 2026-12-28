module

public import AllLevelsAPX.Terminals
public import AllLevelsAPX.Links

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {D : Digraph} {i j n k : ℕ} {e b : Bool} {T : Finset Triple}
  {r : ℕ → ℕ}

theorem cell_score_sum (N : Network) (T : Finset Triple) (k : ℕ)
    (ok : D.valid) (e b : Bool) :
    ((cells k D e b).filter (accepts N T)).card =
      ∑ i ∈ range D.A.length, localValue N T k D e b i := by
  rw [cells, filter_biUnion]
  apply card_biUnion
  intro a ha c hc ne
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (cell_disjoint k ok e b ha hc ne)

theorem forward_sum (D : Digraph) (r : ℕ → ℕ) :
    forward D r = ∑ i ∈ range D.A.length, if earns D r i then 1 else 0 := by
  unfold forward
  rw [indexed_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : earns D r j
  · unfold earns at h
    simp [earns, h]
  · unfold earns at h
    simp [earns, h]

theorem sum_forward (D : Digraph) (r : ℕ → ℕ) (k : ℕ) (e : Bool) :
    (∑ i ∈ range D.A.length, (packetSize k e + (if earns D r i then 1 else 0))) =
      packetSize k e * D.A.length + forward D r := by
  simp [sum_add_distrib, forward_sum, mul_comm]

theorem recovered_injective (N : Network) (T : Finset Triple) (D : Digraph) :
    Set.InjOn (recovered N T D) (↑(range D.n) : Set ℕ) := order_injective _ _ _

theorem stamp_witness {g i w : ℕ} (all : Active k)
    (sub : guards k g (masterX i) (vertex w) ⊆ T)
    (hit : ∀ a ∈ guards k g (masterX i) (vertex w), accepts N T a) :
    let map := dense T ∘ stamp k g (masterX i) (vertex w)
    restrictedInjection k (support T).card map ∧ realizesFrame k N map := by
  let f := stamp k g (masterX i) (vertex w)
  let map := dense T ∘ f
  have inj : Function.Injective f :=
    Function.LeftInverse.injective (g := slot k) (slot_stamp g (masterX_slot _ _) (vertex_slot _ _))
  have live (j : ℕ) (hj : j < (markerSides k).length) : f j ∈ support T :=
    support_stamp all sub hj
  have ri : restrictedInjection k (support T).card map := by
    constructor
    · exact fun j hj l hl h => inj (dense_inj (live j (mem_range.mp hj))
        (live l (mem_range.mp hl)) h)
    · exact fun j hj => dense_valid (live j hj)
  have yes : realizesFrame k N map := by
    intro a ha
    have hh : rename a f ∈ guards k g (masterX i) (vertex w) := by
      rw [guard_image]
      exact mem_image_of_mem _ ha
    have h := hit _ hh
    change displayed N (rename (query (f a.1) (f a.2.1) (f a.2.2)) (dense T)) at h
    rw [rename_query] at h
    exact h
  exact ⟨ri,yes⟩

theorem frame_fork {g i w : ℕ} (hk : 1 ≤ k) (all : Active k)
    (ok : Valid N (support T).card k)
    (trace : Subdivides k N (support T).card)
    (sub : guards k g (masterX i) (vertex w) ⊆ T)
    (hit : ∀ a ∈ guards k g (masterX i) (vertex w), accepts N T a) :
    Nonempty (Fork N (dense T (masterX i))
      (dense T (privateTaxon g (slotH k))) (dense T (vertex w))) := by
  obtain ⟨ri,yes⟩ := stamp_witness all sub hit
  have fork := terminal_fork hk ok trace ri yes
  obtain ⟨_, _, _, hx, hz, nz⟩ := slots hk
  simpa [stamp, hx, hz, Ne.symm nz] using fork

theorem local_arms (k i x u v : ℕ) (e : Bool) :
    guards k i (masterX x) (vertex u) ⊆
      quad e k i (masterX x) (masterZ x) (vertex u) (vertex v) ∧
    guards k i (masterX x) (vertex v) ⊆
      quad e k i (masterX x) (masterZ x) (vertex u) (vertex v) := by
  cases e
  · exact ⟨subset_union_left, subset_union_right⟩
  · exact ⟨subset_union_right.trans subset_union_left, subset_union_right⟩

theorem guarded_data (hk : 1 ≤ k) (all : Active k) (ok : D.valid)
    (valid : Valid N (support T).card k)
    (trace : Subdivides k N (support T).card)
    (hi : i < D.A.length) (sub : cell k D e b i ⊆ T)
    (guardsOK : guarded N T k D e b i) (hit : accepts N T (data D b i)) :
    earns D (recovered N T D) i := by
  let x := anchor b i
  let a := (arcAt D.A i).1
  let d := (arcAt D.A i).2
  have both := local_arms k i x a d e
  have sub' : localGuards k D e b i ⊆ T := (subset_insert _ _).trans sub
  obtain ⟨first⟩ := frame_fork hk all valid trace (both.1.trans sub')
    (fun t ht => guardsOK t (both.1 ht))
  obtain ⟨second⟩ := frame_fork hk all valid trace (both.2.trans sub')
    (fun t ht => guardsOK t (both.2 ht))
  have ends := arc_valid ok hi
  unfold accepts data comparison at hit
  rw [rename_query] at hit
  exact order_respects (label := fun z => dense T (vertex z)) ends.1 ends.2.1
    (comparison_order valid.1 first second hit)

theorem cell_charge (ok : D.valid) (hi : i < D.A.length)
    (honest : guarded N T k D e b i → accepts N T (data D b i) → earns D r i) :
    localValue N T k D e b i ≤ packetSize k e + (if earns D r i then 1 else 0) := by
  have cap := cell_card (k := k) (extra := e) (separate := b) ok hi
  by_cases good : earns D r i
  · rw [ite_eq_left good, ← cap]
    exact card_filter_le _ _
  · rw [ite_eq_right good, add_zero]
    have lt : localValue N T k D e b i < (cell k D e b i).card := by
      apply card_lt_card
      refine ⟨filter_subset _ _, fun full => good (honest ?_ ?_)⟩
      · exact fun a ha => (mem_filter.mp (full (mem_insert_of_mem ha))).2
      · exact (mem_filter.mp (full (mem_insert_self _ _))).2
    omega

theorem cells_charge (hk : 1 ≤ k) (all : Active k) (ok : D.valid)
    (valid : Valid N (support T).card k)
    (trace : Subdivides k N (support T).card)
    (sub : cells k D e b ⊆ T) :
    ((cells k D e b).filter (accepts N T)).card ≤
      packetSize k e * D.A.length + forward D (recovered N T D) := by
  rw [cell_score_sum N T k ok e b, ← sum_forward]
  refine sum_le_sum ?_
  intro i hi
  have incl : cell k D e b i ⊆ T :=
    fun a ha => sub (mem_biUnion.mpr ⟨i, hi, ha⟩)
  exact cell_charge ok (mem_range.mp hi)
    (guarded_data hk all ok valid trace (mem_range.mp hi) incl)

theorem direct_repair (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (all : Active k)
    (N : Network) (valid : Valid N (support (direct k D)).card k)
    (trace : Subdivides k N (support (direct k D)).card) :
    let r := recovered N (direct k D) D
    Set.InjOn r (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (direct k D)) ≤ baseDirect k D + forward D r := by
  refine ⟨recovered_injective .., ?_⟩
  rw [renumber_score (T := direct k D) (cells_form ok k false true)]
  exact cells_charge hk all ok valid trace (e := false) (b := true) (Subset.refl _)

theorem repair_of_projection (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k)
    (all : Active k) (trace : Subdivides k N (support (observations k D b)).card) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank := by
  let T := observations k D b
  refine ⟨recovered N T D, recovered_injective .., ?_⟩
  have split : T = cells k D true b ∪ (if b then junctions k D.A.length else ∅) := by
    cases b <;> simp [T, observations_parts]
  have incl : cells k D true b ⊆ T := split ▸ subset_union_left
  have loc := cells_charge hk all ok hN trace incl
  let extra := if b then junctions k D.A.length else ∅
  have bound : extra.card = if b then 5*linkSize k*(links D.A.length).length else 0 := by
    cases b <;> simp [extra, junctions_card]
  have tot : (T.filter (accepts N T)).card ≤
      ((cells k D true b).filter (accepts N T)).card + extra.card := by
    calc
    _ = (((cells k D true b) ∪ extra).filter (accepts N T)).card :=
      congrArg (fun f => (f.filter (accepts N T)).card) split
    _ ≤ _ := by
      rw [filter_union]
      exact (card_union_le ..).trans (Nat.add_le_add_left (card_filter_le ..) _)
  have total := tot.trans (Nat.add_le_add_right loc _)
  rw [bound, Nat.add_right_comm] at total
  rw [renumber_score (observations_form ok k b)]
  exact total

end AllLevelsAPX
