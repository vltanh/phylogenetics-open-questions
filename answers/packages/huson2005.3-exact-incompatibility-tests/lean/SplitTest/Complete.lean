module

public import SplitTest.Polygon
public import SplitTest.Main

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {E : Type*} {n : ℕ} {D : E ↪ ℕ × ℕ} {S : Finset E}

theorem cross_irrefl (D : E ↪ ℕ × ℕ) : Irreflexive (crosses D) := by
  intro i
  simp [crosses,interlaces]

theorem diagram_free (hs : complete n D S) : Compatible (crosses D) S := by
  have hf := noncrossing _ _ _ hs
  intro i hi j hj h
  have hi' := mem_insert_of_mem (b := (0,n-1)) (mem_map_of_mem D hi)
  have hj' := mem_insert_of_mem (b := (0,n-1)) (mem_map_of_mem D hj)
  exact h.elim (hf _ hi' _ hj') (hf _ hj' _ hi')

theorem outer_absent (hd : labels n D) (S : Finset E) :
    (0,n-1) ∉ S.map D := by
  intro he
  obtain ⟨e, _, h⟩ := mem_map.mp he
  exact ((hd _).mp ⟨e,rfl⟩).2.2 h

theorem support_card (hn : 4 ≤ n) (hd : labels n D) (hs : complete n D S) :
    S.card = n-3 := by
  have h := triangle_card _ _ _ hs
  rw [card_insert_of_notMem (outer_absent hd S),card_map] at h
  omega

variable [Fintype E]

theorem lifted (hn : 4 ≤ n) (hD : labels n D)
    {T : Finset (ℕ × ℕ)} (ht : IntervalTriangulation 0 (n-1) T) :
    ∃ S, complete n D S ∧ T = insert (0,n-1) (S.map D) := by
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
  exact ⟨S, by unfold complete; rw [← he]; exact ht, he⟩

theorem extend_diagonals (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (S : Finset E) : Compatible (crosses D) S ↔ ∃ T, complete n D T ∧ S ⊆ T := by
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
    obtain ⟨T,hT,rfl⟩ := lifted hn hD ht
    refine ⟨T,hT,fun i hi => ?_⟩
    have he := mem_insert.mp (hm (mem_map_of_mem D hi))
    simpa using he.resolve_left ((hD _).mp ⟨i,rfl⟩).2.2
  · rintro ⟨T,hT,hs⟩ i hi j hj
    exact diagram_free hT _ (hs hi) _ (hs hj)

variable [DecidableEq E]

theorem maximal_complete (hn : 4 ≤ n) (hd : labels n D) :
    MaxCompatible (crosses D) S ↔ complete n D S := by
  constructor
  · intro hs
    obtain ⟨T,ht,st⟩ := (extend_diagonals n hn D hd S).mp hs.1
    have eq : T = S := Subset.antisymm (by
      intro i hi
      by_contra miss
      obtain ⟨j,hj,c⟩ := hs.2 _ miss
      exact diagram_free ht j (st hj) i hi c) st
    exact eq ▸ ht
  intro ht
  refine ⟨diagram_free ht,?_⟩
  intro i hi
  by_contra! h
  have he : Compatible (crosses D) (insert i S) := by
    intro j hj k hk
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · exact cross_irrefl D _
    · exact fun c => h _ hk' (Or.symm c)
    · exact h _ hj'
    · exact diagram_free ht _ hj' _ hk'
  obtain ⟨U, hU, sub⟩ := (extend_diagonals n hn D hd _).mp he
  have hx := card_le_card sub
  rw [card_insert_of_notMem hi,support_card hn hd ht,support_card hn hd hU] at hx
  omega

theorem excluded (hn : 4 ≤ n) (hd : labels n D) (hs : MaxCompatible (crosses D) S) :
    (univ \ S).card = (n-2)*(n-3)/2 := by
  rw [card_sdiff_of_subset (subset_univ S),card_univ,diagonal_card n hn D hd,
    support_card hn hd ((maximal_complete hn hd).mp hs),diagonalCount]
  rw [show n*(n-3) = (n-2)*(n-3)+2*(n-3) by rw [← add_mul,Nat.sub_add_cancel (by omega)]]
  omega

end SplitTest
