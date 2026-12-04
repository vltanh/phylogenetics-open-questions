module
public import TripletReflection.Defs
public section

namespace TripletReflection

theorem displayed_wellFormed (X : Taxa) (N : Network) :
    WellFormed X (displayed X N) := by
  classical
  intro t ht
  unfold displayed at ht
  obtain ⟨hprod, hlast⟩ := Finset.mem_filter.mp ht
  obtain ⟨hcell, _⟩ := Finset.mem_product.mp hprod
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hcell
  exact ⟨hsub, hcard, hlast.1⟩

theorem complete_restrict {X B : Taxa} {T : Profile}
    (hc : complete X T) (hB : B ⊆ X) :
    complete B (restrict T B) := by
  constructor
  · intro t ht
    obtain ⟨hT, hsub⟩ := Finset.mem_filter.mp ht
    exact ⟨hsub, (hc.1 t hT).2⟩
  · intro q hq
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
    have hx : q ∈ X.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hsub.trans hB, hcard⟩
    obtain ⟨a, ha, hT⟩ := hc.2 q hx
    exact ⟨a, ha, Finset.mem_filter.mpr ⟨hT, hsub⟩⟩

theorem restricted_options {T : Profile} {q B : Taxa} (h : q ⊆ B) :
    options (restrict T B) q = options T q := by
  ext x
  simp [options, restrict, h]

theorem ambiguous_restrict_subset {X B : Taxa} {T : Profile} (hB : B ⊆ X) :
    ambiguous B (restrict T B) ⊆ ambiguous X T := by
  intro q hq
  obtain ⟨hcell, hops⟩ := Finset.mem_filter.mp hq
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hcell
  rw [restricted_options hsub] at hops
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hB, hcard⟩, hops⟩

theorem cold_restrict {X B : Taxa} {T : Profile} {d : Nat}
    (hB : B ⊆ X) (hd : d ∈ B) (h : cold X T d) :
    cold B (restrict T B) d :=
  ⟨hd, fun q hq => h.2 q (ambiguous_restrict_subset hB hq)⟩

/-- Every live row has one token per open slot. -/
def RowWidth (s : State) : Prop :=
  ∀ q row, row ∈ s.rows q → row.length = s.width

theorem initial_rowWidth (X : Taxa) : RowWidth (initial X) := by
  intro q row hrow
  have hr : row = (X.sort (· ≤ ·)).map (bitFor q) := Finset.mem_singleton.mp hrow
  simp [initial, hr]

theorem removeAtIndices_length (row : List Nat) (indices : Taxa)
    (h : indices ⊆ Finset.range row.length) :
    (removeAtIndices row indices).length = row.length - indices.card := by
  let kept := (List.range row.length).filter (fun i => decide (i ∉ indices))
  have hk : kept.toFinset = Finset.range row.length \ indices := by
    ext i
    simp [kept]
  have hlen : kept.length = row.length - indices.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hk,
      Finset.card_sdiff_of_subset h, Finset.card_range]
  have heq : kept = ((row.zipIdx.filter (fun e => decide (e.2 ∉ indices))).map Prod.snd) := by
    unfold kept
    rw [List.range_eq_range', ← List.zipIdx_map_snd, List.filter_map]
    rfl
  simpa [heq, removeAtIndices] using hlen

theorem join_rowWidth {s : State} {i j : Nat}
    (hs : RowWidth s) (hij : i < j) (hj : j < s.width) :
    RowWidth (join s i j) := by
  intro q next hnext
  obtain ⟨row, hrow, rfl⟩ := Finset.mem_image.mp hnext
  have hlen := hs q row hrow
  have hind : ({i,j} : Taxa) ⊆ Finset.range row.length := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    obtain rfl | rfl := hk
    · exact Finset.mem_range.mpr ((hij.trans hj).trans_eq hlen.symm)
    · exact Finset.mem_range.mpr (hj.trans_eq hlen.symm)
  have hcard : ({i,j} : Taxa).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hij.ne), Finset.card_singleton]
  simp only [join, List.length_append, List.length_singleton, removeAtIndices_length row _ hind,
    hlen, hcard]
  omega

theorem split_rowWidth {s : State} {i : Nat}
    (hs : RowWidth s) (hi : i < s.width) :
    RowWidth (split s i) := by
  intro q next hnext
  obtain ⟨row, hrow, hnext⟩ := Finset.mem_biUnion.mp hnext
  have hlen := hs q row hrow
  have hind : ({i} : Taxa) ⊆ Finset.range row.length := by
    simp [hlen, hi]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnext
  obtain rfl | rfl := hnext
  all_goals
    simp only [split, List.length_append, List.length_cons, List.length_nil,
      removeAtIndices_length row _ hind, Finset.card_singleton, hlen]
    omega

theorem split_row_iff (s : State) (i : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (split s i).rows q ↔
      ∃ row ∈ s.rows q,
        next = removeAtIndices row {i} ++ [row[i]?.getD 0, 0] ∨
        next = removeAtIndices row {i} ++ [0, row[i]?.getD 0] := by
  simp [split, Finset.mem_biUnion]

theorem join_row_iff (s : State) (i j : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (join s i j).rows q ↔
      ∃ row ∈ s.rows q, next = removeAtIndices row {i, j} ++
        [joined (row[i]?.getD 0) (row[j]?.getD 0)] := by
  simp only [join, Finset.mem_image]
  constructor <;> rintro ⟨row, hr, h⟩ <;> exact ⟨row, hr, h.symm⟩

theorem joined_zero_left (b : Nat) : joined 0 b = b := by
  simp [joined]

theorem joined_zero_right (a : Nat) : joined a 0 = a := by
  by_cases h : a = 0 <;> simp [joined, h]

theorem joined_complete_fragment :
    joined 1 6 = 8 ∧ joined 6 1 = 8 ∧
    joined 2 5 = 9 ∧ joined 5 2 = 9 ∧
    joined 4 3 = 10 ∧ joined 3 4 = 10 := by
  decide

theorem transition_rowWidth {W : Nat} {s t : State}
    (hs : RowWidth s) (step : transition W s t) : RowWidth t := by
  obtain ⟨i, j, hij, hjs, rfl⟩ | ⟨_, i, hi, rfl⟩ := step
  · exact join_rowWidth hs hij hjs
  · exact split_rowWidth hs hi

theorem reachable_rowWidth {X : Taxa} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    RowWidth s := by
  induction run with
  | refl => exact initial_rowWidth X
  | tail _ step ih => exact transition_rowWidth ih step

theorem accepted_row_singleton {X : Taxa} {T : Profile} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s)
    (h : accepts X T s) (q : Taxa) (row : List Nat) (hr : row ∈ s.rows q) :
    ∃ a, row = [a] := by
  have hlen := (reachable_rowWidth run q row hr).trans h.1
  exact List.length_eq_one_iff.mp hlen

/-- The exact outgroup profile reported by the final rows. -/
@[expose] def decoded (X : Taxa) (s : State) : Profile :=
  (X.powersetCard 3 ×ˢ X).filter fun t =>
    t.2 ∈ t.1 ∧ [8 + (t.1.sort (· ≤ ·)).idxOf t.2] ∈ s.rows t.1

theorem accepts_iff_decoded {X : Taxa} {T : Profile} {s : State}
    (hT : WellFormed X T) : accepts X T s ↔ s.width = 1 ∧ decoded X s = T := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨hprod, hx, hrow⟩ := Finset.mem_filter.mp ht
      exact (h t.1 (Finset.mem_product.mp hprod).1 t.2 hx).mpr hrow
    · intro ht
      obtain ⟨hs, hc, hx⟩ := hT t ht
      have hcell := Finset.mem_powersetCard.mpr ⟨hs, hc⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hcell, hs hx⟩, hx, (h t.1 hcell t.2 hx).mp ht⟩
  · rintro ⟨hw, heq⟩
    refine ⟨hw, fun q hq x hx => ?_⟩
    have hsub := (Finset.mem_powersetCard.mp hq).1
    rw [← heq]
    simp only [decoded, Finset.mem_filter, Finset.mem_product, hq, hsub hx, hx, true_and]

theorem width_preserved {W : Nat} {s t : State}
    (hs : s.width ≤ W) (step : transition W s t) : t.width ≤ W := by
  obtain ⟨i, j, hij, hjs, rfl⟩ | ⟨h, i, hi, rfl⟩ := step
  · exact (Nat.sub_le _ _).trans hs
  · exact h

theorem reachable_width {X : Taxa} {W : Nat} {s : State}
    (hW : X.card ≤ W)
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    s.width ≤ W := by
  induction run with
  | refl => exact hW
  | tail _ step ih => exact width_preserved ih step

end TripletReflection
