import MissingSeparators.Defs

namespace MissingSeparators

open Finset

variable {q r : ℕ}

private def coreEquiv (q : ℕ) : Core q ≃ Bool ⊕ (Fin q × Bool) where
  toFun
    | .source => .inl false
    | .sink => .inl true
    | .left i => .inr (i, false)
    | .right i => .inr (i, true)
  invFun
    | .inl false => .source
    | .inl true => .sink
    | .inr (i, false) => .left i
    | .inr (i, true) => .right i
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    intro c
    rcases c with b | ⟨i, b⟩ <;> cases b <;> rfl

theorem card_core (q : ℕ) : Fintype.card (Core q) = 2 * q + 2 := by
  rw [Fintype.card_congr (coreEquiv q)]
  simp
  omega

theorem card_phase : Fintype.card Phase = 3 := by decide

theorem card_characters (q r : ℕ) : Fintype.card (Character q r) = 2 * q + 2 + r := by
  simp [Character, card_core]

theorem card_taxa (q r : ℕ) : Fintype.card (Taxon q r) = 3 * q + r + 1 := by
  simp [Taxon, card_phase]
  omega

theorem edge_endpoints_ne (e : Fin q × Phase) : edgeStart e ≠ edgeEnd e := by
  rcases e with ⟨i, p⟩
  cases p <;> simp [edgeStart, edgeEnd]

theorem edge_row_observes (e : Fin q × Phase) (v : Vertex q r) :
    matrix q r (.inl e) v.1 = some v.2 ↔
      v = coreVertex (edgeStart e) ∨ v = coreVertex (edgeEnd e) ∨
        ∃ j : Fin r, v = markerZero j := by
  rcases v with ⟨c, b⟩
  rcases c with c | j
  · by_cases hc : c = edgeStart e ∨ c = edgeEnd e <;> cases b <;>
      simp_all [matrix, coreVertex, markerZero, eq_comm, or_comm, or_left_comm]
  · cases b <;> simp [matrix, coreVertex, markerZero]

theorem all_states_observed (hq : 0 < q) (c : Character q r) (b : Bool) :
    ∃ x : Taxon q r, matrix q r x c = some b := by
  let i₀ : Fin q := ⟨0, hq⟩
  rcases c with c | j
  · cases b with
    | false => exact ⟨.inr ⟨0, by omega⟩, by simp [matrix]⟩
    | true =>
      cases c with
      | source => exact ⟨.inl (i₀, .first), by simp [matrix, edgeStart, edgeEnd]⟩
      | sink => exact ⟨.inl (i₀, .last), by simp [matrix, edgeStart, edgeEnd]⟩
      | left i => exact ⟨.inl (i, .first), by simp [matrix, edgeStart, edgeEnd]⟩
      | right i => exact ⟨.inl (i, .last), by simp [matrix, edgeStart, edgeEnd]⟩
  · cases b with
    | false => exact ⟨.inr ⟨0, by omega⟩, by simp [matrix]⟩
    | true => exact ⟨.inr ⟨r, by omega⟩, by simp [matrix, j.isLt]⟩

theorem matrix_rows_distinct (q r : ℕ) : Function.Injective (matrix q r) := by
  intro x y h
  rcases x with ⟨i, p⟩ | z
  · rcases y with ⟨j, p'⟩ | w
    · have hs := congrFun h (.inl .source)
      have ht := congrFun h (.inl .sink)
      cases p <;> cases p' <;> simp [matrix, edgeStart, edgeEnd] at hs ht
      · by_cases hij : i = j
        · simp [hij]
        · have he := congrFun h (.inl (.left i))
          simp [matrix, edgeStart, edgeEnd, hij] at he
      · by_cases hij : i = j
        · simp [hij]
        · have he := congrFun h (.inl (.left i))
          simp [matrix, edgeStart, edgeEnd, hij] at he
      · by_cases hij : i = j
        · simp [hij]
        · have he := congrFun h (.inl (.right i))
          simp [matrix, edgeStart, edgeEnd, hij] at he
    · have he := congrFun h (.inl (edgeStart (i, p)))
      simp [matrix] at he
  · rcases y with ⟨j, p⟩ | w
    · have he := congrFun h (.inl (edgeStart (j, p)))
      simp [matrix] at he
    · by_cases hz : z = w
      · simpa [hz]
      · rcases lt_or_gt_of_ne (fun hval => hz (Fin.ext hval)) with hzw | hwz
        · let j : Fin r := ⟨z.val, by have := w.isLt; omega⟩
          have he := congrFun h (.inr j)
          simp [matrix, j, hzw] at he
        · let j : Fin r := ⟨w.val, by have := z.isLt; omega⟩
          have he := congrFun h (.inr j)
          simp [matrix, j, hwz] at he

theorem missing_row_background (z : Fin (r + 1)) :
    missingRow q r (.inr z) = ∅ := by
  apply Finset.ext
  intro c
  simp only [missingRow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rcases c with c | j
  · simp [matrix]
  · by_cases hz : j.val < z.val <;> simp [missingRow, matrix, hz]

theorem missing_row_edge (e : Fin q × Phase) :
    (missingRow q r (.inl e)).card = 2 * q := by
  have he : missingRow q r (.inl e) =
      ((univ : Finset (Core q)) \ {edgeStart e, edgeEnd e}).image Sum.inl := by
    apply Finset.ext
    intro c
    simp only [missingRow, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases c with c | j
    · by_cases ha : c = edgeStart e <;> by_cases hb : c = edgeEnd e <;> simp [matrix, ha, hb]
    · simp [matrix]
  rw [he, card_image_of_injective _ Sum.inl_injective,
    card_sdiff_of_subset (subset_univ _), card_univ,
    card_pair (edge_endpoints_ne e), card_core]
  omega

theorem missing_total (q r : ℕ) : missingTotal q r = 6 * q ^ 2 := by
  unfold missingTotal
  rw [Fintype.sum_sum_type]
  simp [missing_row_background, missing_row_edge, Fintype.card_prod, card_phase]
  ring

theorem missing_column_bound (c : Character q r) :
    (missingColumn q r c).card ≤ 3 * q := by
  have hs : missingColumn q r c ⊆
      (univ : Finset (Fin q × Phase)).image Sum.inl := by
    intro x hx
    rcases x with e | z
    · exact mem_image.mpr ⟨e, mem_univ _, rfl⟩
    · have hx' : matrix q r (.inr z) c = none := (mem_filter.mp hx).2
      rcases c with c | j
      · simp [matrix] at hx'
      · by_cases hz : j.val < z.val <;> simp [matrix, hz] at hx'
  have hc := card_le_card hs
  simpa [card_image_of_injective _ Sum.inl_injective, card_phase,
    Nat.mul_comm] using hc

theorem dense_rows (q p : ℕ) (x : Taxon q (3 * p * q)) :
    (p + 1) * (missingRow q (3 * p * q) x).card <
      Fintype.card (Character q (3 * p * q)) := by
  rw [card_characters]
  rcases x with e | z
  · rw [missing_row_edge]
    nlinarith
  · rw [missing_row_background]
    simp

theorem dense_columns (q p : ℕ) (c : Character q (3 * p * q)) :
    (p + 1) * (missingColumn q (3 * p * q) c).card <
      Fintype.card (Taxon q (3 * p * q)) := by
  rw [card_taxa]
  have hb := Nat.mul_le_mul_left (p + 1) (missing_column_bound c)
  nlinarith

end MissingSeparators
