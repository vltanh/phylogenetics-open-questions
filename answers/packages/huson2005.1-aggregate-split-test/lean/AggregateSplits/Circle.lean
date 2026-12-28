module

public import AggregateSplits.CircleDefs
public import AggregateSplits.Completion

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem crossing_criterion (n : ℕ) (a b : ℕ × ℕ) (ha : internal n a) (hb : internal n b) :
    incompatible n a b ↔ (interlaces a b ∨ interlaces b a) := by
  unfold internal at ha hb
  unfold incompatible separates interlaces
  constructor
  · rintro ⟨⟨x,hx,hxa,hxb⟩, ⟨y,hy,hya,hyb⟩, ⟨z,hz,hza,hzb⟩, _⟩
    omega
  · rintro (h|h)
    · exact ⟨⟨b.1, by omega⟩, ⟨a.1, by omega⟩, ⟨a.2, by omega⟩, ⟨n-1, by omega⟩⟩
    · exact ⟨⟨a.1, by omega⟩, ⟨b.2,by omega⟩, ⟨b.1,by omega⟩, ⟨n-1,by omega⟩⟩

def fan (n i : ℕ) := (Ico (i+2) n).image fun j => (i,j)

def allChords (n : ℕ) := (range (n-2)).biUnion (fan n)

theorem mem_chords (n : ℕ) (a : ℕ × ℕ) :
    a ∈ allChords n ↔ a.1+1 < a.2 ∧ a.2 < n := by
  rcases a with ⟨i,j⟩
  simp [allChords, fan]
  omega

theorem chords_card (n : ℕ) (hn : 4 ≤ n) : (allChords n).card = diagonalCount n + 1 := by
  have hd : ((range (n-2) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fan n) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,hl⟩ := mem_image.mp hb
    exact hij (congrArg Prod.fst hl.symm)
  have hc : (allChords n).card = ∑ i ∈ range (n-2), (i+1) := by
    rw [allChords, card_biUnion hd, ← sum_range_reflect (fun i => i+1)]
    refine sum_congr rfl fun i hi => ?_
    rw [fan, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Ico]
    have := mem_range.mp hi
    omega
  have he : 2 * diagonalCount n = n * (n-3) := by
    apply Nat.two_mul_div_two_of_even
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  rw [hc, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have hh := sum_range_id_mul_two (n-2)
  rw [show n-2-1 = n-3 by omega] at hh
  rw [show n * (n-3) = (n-2)*(n-3)+2*(n-3) by rw [← add_mul, Nat.sub_add_cancel (by omega)]] at he
  omega

omit [DecidableEq E] in
theorem diagonal_card {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) : Fintype.card E = diagonalCount n := by
  have hm : univ.map D = (allChords n).erase (0,n-1) := by
    ext a
    simp only [Finset.mem_map, mem_univ, true_and, hD a, mem_erase, mem_chords, internal]
    tauto
  have he : (0,n-1) ∈ allChords n := (mem_chords _ _).mpr (by simp; omega)
  rw [← card_univ, ← card_map D, hm, card_erase_of_mem he, chords_card n hn, Nat.add_sub_cancel]

variable {n : ℕ} {D : E ↪ ℕ × ℕ} {F : CompletionFamily E}

omit [Fintype E] [DecidableEq E] in
theorem diagram_free (hc : triangular n D F) {S : Finset E} (hs : S ∈ F) :
    independent D S := by
  have hf := noncrossing _ _ _ ((hc S).mp hs)
  intro i hi j hj h
  have hi' := mem_insert_of_mem (b := (0,n-1)) (mem_map_of_mem D hi)
  have hj' := mem_insert_of_mem (b := (0,n-1)) (mem_map_of_mem D hj)
  exact h.elim (hf _ hi' _ hj') (hf _ hj' _ hi')

omit [DecidableEq E] in
theorem lifted (hn : 4 ≤ n) (hD : labels n D) (hc : triangular n D F)
    {T : Finset (ℕ × ℕ)} (ht : IntervalTriangulation 0 (n-1) T) :
    ∃ S ∈ F, T = insert (0,n-1) (S.map D) := by
  let S := univ.filter fun i => D i ∈ T
  have hb : (0,n-1) ∈ T := by
    have h : ∀ i j U, IntervalTriangulation i j U → i+1 < j → (i,j) ∈ U := by
      intro i j U h
      cases h with
      | side i => simp
      | split => exact fun _ => mem_insert_self _ _
    exact h _ _ _ ht (by omega)
  have he : T = insert (0,n-1) (S.map D) := by
    ext a
    constructor
    · intro ha
      by_cases h : a = (0,n-1)
      · exact mem_insert.mpr (Or.inl h)
      obtain ⟨_,hw,hl⟩ := diagonal_bounds ht ha
      obtain ⟨i,rfl⟩ := (hD a).mpr ⟨hw, by omega, h⟩
      exact mem_insert_of_mem (mem_map_of_mem D (mem_filter.mpr ⟨mem_univ i, ha⟩))
    · intro ha
      rcases mem_insert.mp ha with rfl|hm
      · exact hb
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hm
      exact (mem_filter.mp hi).2
  exact ⟨S, (hc _).mpr (he ▸ ht), he⟩

omit [DecidableEq E] in
theorem extend_diagonals {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) (F : CompletionFamily E) (hc : triangular n D F)
    (S : Finset E) : independent D S ↔ ∃ T ∈ F, S ⊆ T := by
  constructor
  · intro h
    have hb : ∀ a ∈ S.map D, 0 ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ n-1 := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      have he := (hD _).mp ⟨i,rfl⟩
      exact ⟨Nat.zero_le _, he.1, Nat.le_pred_of_lt he.2.1⟩
    have hf : ∀ a ∈ S.map D, ∀ b ∈ S.map D, ¬interlaces a b := by
      intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact fun h' => h _ hi _ hj (Or.inl h')
    obtain ⟨U,ht,hm⟩ := completion 0 (n-1) _ (by omega) hb hf
    obtain ⟨T,hT,rfl⟩ := lifted hn hD hc ht
    refine ⟨T,hT,fun i hi => ?_⟩
    have he := mem_insert.mp (hm (mem_map_of_mem D hi))
    simpa using he.resolve_left ((hD _).mp ⟨i,rfl⟩).2.2
  · rintro ⟨T,hT,hs⟩ i hi j hj
    exact diagram_free hc hT _ (hs hi) _ (hs hj)

theorem polygon_family {E : Type*} [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 4 ≤ n) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (F : CompletionFamily E) (hc : triangular n D F) :
    F.Nonempty ∧ UniformCard F (n-3) ∧ F.card ≤ 4^(n-2) ∧
      (∀ S ∈ F, ∀ i ∈ S, ∀ j ∈ S, ¬crosses D i j) ∧
      (∀ S ∈ F, ∀ i ∉ S, ∃ j ∈ S, crosses D i j) := by
  obtain ⟨hu,hk⟩ := completed_size n hn D (fun i => ((hD _).mp ⟨i,rfl⟩).2.2) F
    (fun S hs => (hc _).mp hs)
  obtain ⟨S,hS,_⟩ := (extend_diagonals n hn D hD F hc ∅).mp (by simp [independent])
  refine ⟨⟨S,hS⟩, hu, hk, fun T ht => diagram_free hc ht, ?_⟩
  intro T ht i hi
  by_contra! h
  have he : independent D (insert i T) := by
    intro j hj k hK
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hK with rfl|hk
    · simp [crosses, interlaces]
    · exact h k hk
    · exact fun h' => h j hj' (Or.symm h')
    · exact diagram_free hc ht _ hj' _ hk
  obtain ⟨U, hU, hs⟩ := (extend_diagonals n hn D hD F hc _).mp he
  have hx := card_le_card hs
  rw [card_insert_of_notMem hi, hu _ ht, hu _ hU] at hx
  omega

end AggregateSplits
