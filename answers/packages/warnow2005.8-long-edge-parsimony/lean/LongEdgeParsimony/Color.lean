module

public import LongEdgeParsimony.PadDistance

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {M q b : ℕ}


theorem leaf_weight (T : LongEdgeParsimony.BinaryTree V) (v : V) (hv : v ∈ Leaves T)
    (w : ℕ) : (∑ e ∈ Edges T, if v ∈ e then w else 0) = w := by
  classical
  have he : Edges T = T.graph.edgeFinset := by ext; simp [Edges]
  have hx := (mem_filter.mp hv).2
  rw [← sum_filter, sum_const,he,← SimpleGraph.incidenceFinset_eq_filter,
    SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_def,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    hx, one_smul]

noncomputable def color (T : LongEdgeParsimony.BinaryTree V) (u v : V) : V :=
  if v ∈ Leaves T then v else u

theorem color_bound (T : LongEdgeParsimony.BinaryTree V) (u : V) (hu : u ∈ Leaves T)
    (step : V → ℕ) (w : ℕ) :
    (∑ e ∈ Edges T, if step (color T u (ends e).1) = step (color T u (ends e).2)
      then 0 else w) ≤ ((Leaves T).card-1)*w := by
  have charge (e : Sym2 V) :
      (if step (color T u (ends e).1) = step (color T u (ends e).2) then 0 else w) ≤
        ∑ v ∈ (Leaves T).erase u, if v ∈ e then w else 0 := by
    split
    · exact Nat.zero_le _
    rename_i he
    have hz (v : V) (hv : v ∉ (Leaves T).erase u) : color T u v = u := by
      unfold color
      split
      · by_contra hn
        exact hv (mem_erase.mpr ⟨hn, by assumption⟩)
      · rfl
    have hv : ∃ v ∈ (Leaves T).erase u, v ∈ e := by
      by_contra! hn
      have ha := hz _ (fun h => hn _ h ((ends_mem _ e).mpr (.inl rfl)))
      have hb := hz _ (fun h => hn _ h ((ends_mem _ e).mpr (.inr rfl)))
      exact he (by rw [ha,hb])
    obtain ⟨v,hv,he⟩ := hv
    exact le_trans (ite_eq_left he).symm.le (single_le_sum (f := fun v =>
      if v ∈ e then w else 0) (fun _ _ => Nat.zero_le _) hv)
  apply le_trans (sum_le_sum fun e _ => charge e)
  rw [sum_comm]
  apply le_of_eq
  calc
    _ = ∑ _ ∈ (Leaves T).erase u, w :=
      sum_congr rfl fun v hv => leaf_weight T v (mem_erase.mp hv).2 w
    _ = _ := by simp [card_erase_of_mem hu]

theorem padded_upper (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ)
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G ≤ 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (Leaves T).card by have := vertex_count T; omega)
  let gen := fun v x => (⟨CoreWord L x ++ PadWord P (step v),hValid x v⟩ : Genome M)
  let G := fun v => gen v (D v)
  obtain ⟨X,hX,hx⟩ := best_bits T D
  let B := fun v => gen (color T u v) (X v)
  have hb : Fits T G B := by intro v hv; simp [B,color,hv,hX v hv,G]
  apply le_trans (minimum_le _ _ _ _ hb)
  rw [←hx, BCost, EdgeSum]
  apply le_trans _ (Nat.add_le_add_left (color_bound T u hu step (q+1)) _)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  exact pad_mixed L P _ _ (gen (color T u (ends e).1)) (fun _ => rfl) _ _ _ rfl

end LongEdgeParsimonyProof
