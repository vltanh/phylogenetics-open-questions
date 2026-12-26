module
public import MarkedSplits.Defs

@[expose] public noncomputable section
namespace MarkedSplits

/-- Predecessors are queried by their strict order in the remaining points. -/
def frontier (predecessor : V → V → Bool) (points : Finset V) : Finset V :=
  points.filter (fun v => ∀ u ∈ points, predecessor u v = false)

def extensions (predecessor : V → V → Bool) (w : ℕ) :
    ℕ → Finset V → Finset (List V)
  | 0, pts => if pts = ∅ then {[]} else ∅
  | fuel+1, pts =>
    if pts = ∅ then {[]}
    else
      let ready := frontier predecessor pts
      if ready.card ≤ w then
        ready.biUnion fun v =>
          (extensions predecessor w fuel (pts.erase v)).image (List.cons v)
      else ∅

/-- Each recursion has at most w children, and the empty order occurs once. -/
theorem width_enumeration_bound (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) : (extensions predecessor w fuel pts).card ≤ (max 1 w)^fuel := by
  induction fuel generalizing pts with
  | zero => by_cases hx : pts = ∅ <;> simp [extensions, hx]
  | succ fuel ih =>
    by_cases hx : pts = ∅
    · simp only [extensions, hx, ite_true, Finset.card_singleton]
      exact Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    · by_cases hwidth : (frontier predecessor pts).card ≤ w
      · simp only [extensions, hx, hwidth, ite_false, ite_true]
        refine (Finset.card_biUnion_le_card_mul _ _ ((max 1 w)^fuel) ?_).trans ?_
        · intro v _
          exact Finset.card_image_le.trans (ih (pts.erase v))
        · rw [pow_succ, mul_comm ((max 1 w)^fuel)]
          exact Nat.mul_le_mul_right _ (hwidth.trans (le_max_right _ _))
      · simp [extensions, hx, hwidth]

/-- A complete order that chooses an available point at every step appears
in the finite family whenever the successive frontiers meet the width bound. -/
inductive AvailableOrder (predecessor : V → V → Bool) (w : ℕ) : Finset V → List V → Prop where
  | empty : AvailableOrder predecessor w ∅ []
  | next {pts : Finset V} {v : V} {tail : List V} :
      v ∈ frontier predecessor pts → (frontier predecessor pts).card ≤ w →
      AvailableOrder predecessor w (pts.erase v) tail →
      AvailableOrder predecessor w pts (v :: tail)

theorem available_order_enumerated (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) (order : List V) (h : AvailableOrder predecessor w pts order)
    (hlen : order.length ≤ fuel) : order ∈ extensions predecessor w fuel pts := by
  induction h generalizing fuel with
  | empty => cases fuel <;> simp [extensions]
  | @next pts v tail hfront hwidth htail ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hn : pts ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_filter.mp hfront).1
      rw [extensions, if_neg hn, if_pos hwidth]
      exact Finset.mem_biUnion.mpr ⟨v,hfront,Finset.mem_image.mpr
        ⟨tail,ih fuel (by simpa using hlen),rfl⟩⟩

/-- The minimal remaining points form an antichain in each colour order. -/
theorem width_bounds_frontier (H : Coloured) (w : ℕ) (i : Fin 4) (pts : Finset V)
    (hs : pts ⊆ hidden H) (hw : WidthLE H w) :
    (frontier (fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)) pts).card ≤ w := by
  classical
  let p := fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)
  change (frontier p pts).card ≤ w
  apply hw i (frontier p pts) ((Finset.filter_subset _ _).trans hs)
  intro u hu v hv huv huv'
  have h := (Finset.mem_filter.mp hv).2 u ((Finset.mem_filter.mp hu).1)
  simp [p, huv, huv'] at h

/-- A single-colour witness that uses both child arcs meets the definition
of a visible split. A shared hull edge gives such a witness. -/
theorem shared_arc_excludes_hidden (H : Coloured) (v a b : V) (i : Fin 4)
    (ha : ∀ j, (v,a) ∈ H.paths j) (hb : (v,b) ∈ H.paths i) (hab : a ≠ b) :
    v ∉ hidden H := by
  intro h
  have hs : (post (H.paths i) v).card < 2 := ((Finset.mem_filter.mp h).2.2) i
  have hmem (c : V) (hc : (v,c) ∈ H.paths i) : c ∈ post (H.paths i) v := by
    unfold post
    exact Finset.mem_image.mpr ⟨(v,c), Finset.mem_filter.mpr ⟨hc,rfl⟩,rfl⟩
  have hsub : ({a,b} : Finset V) ⊆ post (H.paths i) v := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hmem _ (ha i)
    · rw [Finset.mem_singleton.mp ht]
      exact hmem _ hb
  have hc : 2 ≤ (post (H.paths i) v).card := by simpa [hab] using Finset.card_le_card hsub
  omega

end MarkedSplits
