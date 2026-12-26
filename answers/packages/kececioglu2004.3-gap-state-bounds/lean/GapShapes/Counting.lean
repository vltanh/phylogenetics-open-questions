module

public import GapShapes.Defs

@[expose] public section

namespace GapShapes

theorem card_prepend (s : Step) (T : Finset Word) :
    (prepend s T).card = T.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact (List.cons.inj h).2

theorem prepend_disjoint {s t : Step} (h : s ≠ t) (A B : Finset Word) :
    Disjoint (prepend s A) (prepend t B) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  rcases Finset.mem_image.mp hw with ⟨a, _, ha⟩
  rcases Finset.mem_image.mp hw' with ⟨b, _, hb⟩
  exact h (List.cons.inj (ha.trans hb.symm)).1

theorem left_subset (r s : ℕ) :
    prepend .left (traces r s) ⊆ traces (r + 1) s := by
  cases s with
  | zero =>
      simpa only [traces] using Finset.Subset.refl (prepend .left (traces r 0))
  | succ s =>
      rw [traces]
      exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem right_subset (r s : ℕ) :
    prepend .right (traces r s) ⊆ traces r (s + 1) := by
  cases r with
  | zero =>
      simpa only [traces] using Finset.Subset.refl (prepend .right (traces 0 s))
  | succ r =>
      rw [traces]
      exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

/-- Erasing unoccupied columns gives every anchor interleaving, exactly. -/
theorem mergeWords_eq_traces (a b : List Bool) :
    mergeWords a b = traces (ones a) (ones b) := by
  have hf : emit false false = id := by funext w; rfl
  have hr : emit false true = List.cons .right := by funext w; rfl
  have hl : emit true false = List.cons .left := by funext w; rfl
  have hb : emit true true = List.cons .both := by funext w; rfl
  induction a generalizing b with
  | nil =>
      induction b with
      | nil => simp [mergeWords, traces, ones]
      | cons b bs ih =>
          cases b <;> simp [mergeWords, hf, hr, hl, hb, ones, ih, traces, prepend]
  | cons a as iha =>
      induction b with
      | nil =>
          cases a <;> simp [mergeWords, hf, hr, hl, hb, ones, iha, traces, prepend]
      | cons b bs ihb =>
          cases a <;> cases b
          · simp [mergeWords, hf, hr, hl, hb, ones, iha, ihb]
          · simp only [mergeWords, hf, hr, hl, hb, ones, iha, ihb, Finset.image_id]
            change (traces (ones as) (ones bs + 1) ∪
                prepend .right (traces (ones as) (ones bs))) ∪
                prepend .right (traces (ones as) (ones bs)) = _
            rw [Finset.union_eq_left.mpr (right_subset _ _),
              Finset.union_eq_left.mpr (right_subset _ _)]
          · simp only [mergeWords, hf, hr, hl, hb, ones, iha, ihb, Finset.image_id]
            change (prepend .left (traces (ones as) (ones bs)) ∪
                traces (ones as + 1) (ones bs)) ∪
                prepend .left (traces (ones as) (ones bs)) = _
            rw [Finset.union_eq_right.mpr (left_subset _ _),
              Finset.union_eq_left.mpr (left_subset _ _)]
          · simp only [mergeWords, hf, hr, hl, hb, ones, iha, ihb]
            change (prepend .left (traces (ones as) (ones bs + 1)) ∪
                prepend .right (traces (ones as + 1) (ones bs))) ∪
                prepend .both (traces (ones as) (ones bs)) =
                traces (ones as + 1) (ones bs + 1)
            rw [traces]

/-- The three possible first block types are disjoint. -/
theorem card_traces (r s : ℕ) : (traces r s).card = delannoy r s := by
  induction r using Nat.strong_induction_on generalizing s with
  | ind r ihr =>
      induction s using Nat.strong_induction_on with
      | ind s ihs =>
          cases r with
          | zero =>
              cases s with
              | zero => simp [traces, delannoy]
              | succ s =>
                  rw [traces, card_prepend, ihs s (by omega)]
                  simp [delannoy]
          | succ r =>
              cases s with
              | zero =>
                  rw [traces, card_prepend, ihr r (by omega) 0]
                  cases r <;> simp [delannoy]
              | succ s =>
                  rw [traces, Finset.card_union_of_disjoint
                    (Finset.disjoint_union_left.mpr
                      ⟨prepend_disjoint (by decide) _ _,
                       prepend_disjoint (by decide) _ _⟩),
                    Finset.card_union_of_disjoint (prepend_disjoint (by decide) _ _)]
                  simp only [card_prepend]
                  rw [ihr r (by omega) (s + 1), ihs s (by omega),
                    ihr r (by omega) s]
                  rw [delannoy]

/-- Exact count for actual column-merge outputs in anchor-word form. -/
theorem raw_shape_count (a b : List Bool) :
    (mergeWords a b).card = delannoy (ones a) (ones b) := by
  rw [mergeWords_eq_traces, card_traces]

theorem delannoy_step_left (r s : ℕ) : delannoy r s ≤ delannoy (r + 1) s := by
  rw [← card_traces, ← card_traces, ← card_prepend .left (traces r s)]
  exact Finset.card_le_card (left_subset r s)

theorem delannoy_step_right (r s : ℕ) : delannoy r s ≤ delannoy r (s + 1) := by
  rw [← card_traces, ← card_traces, ← card_prepend .right (traces r s)]
  exact Finset.card_le_card (right_subset r s)

theorem delannoy_mono {r s R S : ℕ} (hr : r ≤ R) (hs : s ≤ S) :
    delannoy r s ≤ delannoy R S := by
  have hleft : delannoy r s ≤ delannoy R s := by
    induction R, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (delannoy_step_left n s)
  have hright : delannoy R s ≤ delannoy R S := by
    induction S, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (delannoy_step_right R n)
  exact hleft.trans hright

/-- A rectangular exponential majorant; no asymptotic result is imported. -/
theorem delannoy_le_product (r s : ℕ) (x y : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y + 1 ≤ x * y) :
    (delannoy r s : ℝ) ≤ x ^ r * y ^ s := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  induction r using Nat.strong_induction_on generalizing s with
  | ind r ihr =>
      induction s using Nat.strong_induction_on with
      | ind s ihs =>
          cases r with
          | zero => simpa [delannoy] using (one_le_pow₀ hy : 1 ≤ y ^ s)
          | succ r =>
              cases s with
              | zero => simpa [delannoy] using (one_le_pow₀ hx : 1 ≤ x ^ (r + 1))
              | succ s =>
                  have ha := ihr r (by omega) (s + 1)
                  have hb := ihs s (by omega)
                  have hc := ihr r (by omega) s
                  have hd := mul_le_mul_of_nonneg_left hxy
                    (mul_nonneg (pow_nonneg hx0 r) (pow_nonneg hy0 s))
                  rw [delannoy]
                  push_cast
                  simp only [pow_succ] at ha hb ⊢
                  nlinarith

theorem delannoy_le_three (r s : ℕ) : delannoy r s ≤ 3 ^ (r + s) := by
  have h := delannoy_le_product r s 3 3 (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_add] at h
  exact_mod_cast h

theorem raw_shape_bound (a b : List Bool) {R S : ℕ}
    (ha : ones a ≤ R) (hb : ones b ≤ S) :
    (mergeWords a b).card ≤ delannoy R S := by
  rw [raw_shape_count]
  exact delannoy_mono ha hb

/-- The bound is attained by consecutive anchor columns, at every parameter pair. -/
theorem all_anchor_sharp (r s : ℕ) :
    (mergeWords (List.replicate r true) (List.replicate s true)).card =
      delannoy r s := by
  have hc : ∀ n : ℕ, ones (List.replicate n true) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ones, ih]
  rw [raw_shape_count, hc, hc]

/-- Every enumerated trace consumes exactly its two specified block counts. -/
theorem trace_uses (r s : ℕ) {w : Word} (hw : w ∈ traces r s) :
    leftUses w = r ∧ rightUses w = s := by
  induction r using Nat.strong_induction_on generalizing s w with
  | ind r ihr =>
      induction s using Nat.strong_induction_on generalizing w with
      | ind s ihs =>
          cases r with
          | zero =>
              cases s with
              | zero =>
                  have he : w = [] := by simpa [traces] using hw
                  subst w
                  exact ⟨rfl, rfl⟩
              | succ s =>
                  rw [traces] at hw
                  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                  obtain ⟨hl, hr⟩ := ihs s (by omega) (w := v) hv
                  simp [leftUses, rightUses, hl, hr]
          | succ r =>
              cases s with
              | zero =>
                  rw [traces] at hw
                  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                  obtain ⟨hl, hr⟩ := ihr r (by omega) 0 (w := v) hv
                  simp [leftUses, rightUses, hl, hr]
              | succ s =>
                  rw [traces] at hw
                  rcases Finset.mem_union.mp hw with hw | hw
                  · rcases Finset.mem_union.mp hw with hw | hw
                    · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                      obtain ⟨hl, hr⟩ := ihr r (by omega) (s + 1) (w := v) hv
                      simp [leftUses, rightUses, hl, hr]
                    · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                      obtain ⟨hl, hr⟩ := ihs s (by omega) (w := v) hv
                      simp [leftUses, rightUses, hl, hr]
                  · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                    obtain ⟨hl, hr⟩ := ihr r (by omega) s (w := v) hv
                    simp [leftUses, rightUses, hl, hr]

/-- The anchor word is recoverable from the actual ordered row blocks.
In particular, Boolean side labels have lost no information about the shape. -/
theorem decode_decorate {α β : Type*} (w : Word)
    (A : List (Finset α)) (B : List (Finset β))
    (hA : ∀ a ∈ A, a.Nonempty) (hB : ∀ b ∈ B, b.Nonempty)
    (hl : leftUses w = A.length) (hr : rightUses w = B.length) :
    decode (decorate w A B) = w := by
  induction w generalizing A B with
  | nil => rfl
  | cons c w ih =>
      cases c with
      | left =>
          cases A with
          | nil => simp [leftUses] at hl
          | cons a as =>
              have ha := hA a (by simp)
              have has : ∀ x ∈ as, x.Nonempty := by
                intro x hx
                exact hA x (by simp [hx])
              have hl' : leftUses w = as.length := by simpa [leftUses] using hl
              have hr' : rightUses w = B.length := by simpa [rightUses] using hr
              have hi := ih as B has hB hl' hr'
              simp [decorate, decode, emit, ha, hi]
      | right =>
          cases B with
          | nil => simp [rightUses] at hr
          | cons b bs =>
              have hb := hB b (by simp)
              have hbs : ∀ y ∈ bs, y.Nonempty := by
                intro y hy
                exact hB y (by simp [hy])
              have hl' : leftUses w = A.length := by simpa [leftUses] using hl
              have hr' : rightUses w = bs.length := by simpa [rightUses] using hr
              have hi := ih A bs hA hbs hl' hr'
              simp [decorate, decode, emit, hb, hi]
      | both =>
          cases A with
          | nil => simp [leftUses] at hl
          | cons a as =>
              cases B with
              | nil => simp [rightUses] at hr
              | cons b bs =>
                  have ha := hA a (by simp)
                  have hb := hB b (by simp)
                  have has : ∀ x ∈ as, x.Nonempty := by
                    intro x hx
                    exact hA x (by simp [hx])
                  have hbs : ∀ y ∈ bs, y.Nonempty := by
                    intro y hy
                    exact hB y (by simp [hy])
                  have hl' : leftUses w = as.length := by simpa [leftUses] using hl
                  have hr' : rightUses w = bs.length := by simpa [rightUses] using hr
                  have hi := ih as bs has hbs hl' hr'
                  simp [decorate, decode, emit, ha, hb, hi]

/-- Attaching the fixed nonempty row blocks to traces is injective. -/
theorem decorate_injOn {α β : Type*}
    (A : List (Finset α)) (B : List (Finset β))
    (hA : ∀ a ∈ A, a.Nonempty) (hB : ∀ b ∈ B, b.Nonempty) :
    Set.InjOn (fun w => decorate w A B) (traces A.length B.length) := by
  intro w hw v hv he
  obtain ⟨wl, wr⟩ := trace_uses _ _ hw
  obtain ⟨vl, vr⟩ := trace_uses _ _ hv
  have hd := congrArg decode he
  rw [decode_decorate w A B hA hB wl wr,
    decode_decorate v A B hA hB vl vr] at hd
  exact hd

/-- Exact count in the concrete ordered row-block representation. -/
theorem card_decorated_traces {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : List (Finset α)) (B : List (Finset β))
    (hA : ∀ a ∈ A, a.Nonempty) (hB : ∀ b ∈ B, b.Nonempty) :
    ((traces A.length B.length).image (fun w => decorate w A B)).card =
      delannoy A.length B.length := by
  rw [Finset.card_image_of_injOn (decorate_injOn A B hA hB), card_traces]

theorem lastBlock_nonempty {k : ℕ} (last : Fin k → ℕ) {c : ℕ}
    (hc : c ∈ anchors last) : (lastBlock last c).Nonempty := by
  have hm : c ∈ Finset.univ.image last := Finset.mem_of_mem_erase hc
  rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
  exact ⟨u, by simp [lastBlock, hu]⟩

theorem anchorBlocks_nonempty {k : ℕ} (last : Fin k → ℕ) :
    ∀ a ∈ anchorBlocks last, a.Nonempty := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
  exact lastBlock_nonempty last (by simpa using hc)

theorem anchorBlocks_length {k : ℕ} (last : Fin k → ℕ) :
    (anchorBlocks last).length = (anchors last).card := by
  simp [anchorBlocks]

/-- Each block contains exactly the rows bearing its column index. -/
@[simp]
theorem mem_lastBlock {k : ℕ} (last : Fin k → ℕ) (u : Fin k) (c : ℕ) :
    u ∈ lastBlock last c ↔ last u = c := by
  simp [lastBlock]

/-- Distinct original column indices never share a row. -/
theorem lastBlocks_disjoint {k : ℕ} (last : Fin k → ℕ) {c d : ℕ} (h : c ≠ d) :
    Disjoint (lastBlock last c) (lastBlock last d) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hc : last u = c := (mem_lastBlock last u c).mp hu
  have hd : last u = d := (mem_lastBlock last u d).mp hv
  exact h (hc.symm.trans hd)

/-- Every row appears in the sentinel or in an occupied positive column. -/
theorem row_covered {k : ℕ} (last : Fin k → ℕ) (u : Fin k) :
    u ∈ lastBlock last 0 ∨ ∃ a ∈ anchorBlocks last, u ∈ a := by
  by_cases h : last u = 0
  · exact Or.inl ((mem_lastBlock last u 0).mpr h)
  · apply Or.inr
    refine ⟨lastBlock last (last u), ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨last u, ?_, rfl⟩
      have hm : last u ∈ anchors last := by
        apply Finset.mem_erase.mpr
        exact ⟨h, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
      simpa using hm
    · simp

/-- Counting true entries in a membership mask counts the selected elements. -/
theorem ones_membership_mask {α : Type*} [DecidableEq α]
    (cols : List α) (selected : Finset α) (hn : cols.Nodup)
    (hc : ∀ c ∈ selected, c ∈ cols) :
    ones (cols.map (fun c => decide (c ∈ selected))) = selected.card := by
  have hcount :
      ones (cols.map (fun c => decide (c ∈ selected))) =
        cols.countP (fun c => decide (c ∈ selected)) := by
    clear hn hc
    induction cols with
    | nil => rfl
    | cons c cs ih =>
        by_cases h : c ∈ selected <;> simp [ones, h, ih]
  have hf : cols.toFinset.filter (fun c => c ∈ selected) = selected := by
    ext c
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hc c h, h⟩⟩
  rw [hcount]
  have hp := hn.card_eq_countP (P := fun c => c ∈ selected)
  rw [hf] at hp
  exact hp.symm

/-- The original-column mask has exactly one true entry per occupied positive
last-letter column, without assuming a count correspondence. -/
theorem ones_anchorMask {k : ℕ} (last : Fin k → ℕ) (N : ℕ)
    (hN : ∀ u, last u ≤ N) : ones (anchorMask last N) = (anchors last).card := by
  apply ones_membership_mask (List.Ico 1 (N + 1)) (anchors last)
    (List.Ico.nodup 1 (N + 1))
  intro c hc
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hc
  rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
  apply List.Ico.mem.mpr
  have hb := hN u
  constructor <;> omega

/-- Inserting the fixed initial block cannot identify two different shapes. -/
theorem withSentinel_injective {α β : Type*} (a : Finset α) (b : Finset β) :
    Function.Injective (withSentinel a b) := by
  intro s t h
  by_cases he : a.Nonempty ∨ b.Nonempty
  · simpa [withSentinel, he] using h
  · simpa [withSentinel, he] using h

/-- The actual last-index row blocks, including all unseen rows in one initial
block, have exactly the count used in the deterministic and moment bounds. -/
theorem card_last_index_shapes {k l : ℕ} (a : Fin k → ℕ) (b : Fin l → ℕ) :
    ((traces (anchorBlocks a).length (anchorBlocks b).length).image
      (fun w => withSentinel (lastBlock a 0) (lastBlock b 0)
        (decorate w (anchorBlocks a) (anchorBlocks b)))).card = stateCount a b := by
  have hinj : Set.InjOn
      (fun w => withSentinel (lastBlock a 0) (lastBlock b 0)
        (decorate w (anchorBlocks a) (anchorBlocks b)))
      (traces (anchorBlocks a).length (anchorBlocks b).length) := by
    intro w hw v hv he
    apply decorate_injOn (anchorBlocks a) (anchorBlocks b)
      (anchorBlocks_nonempty a) (anchorBlocks_nonempty b) hw hv
    exact withSentinel_injective _ _ he
  rw [Finset.card_image_of_injOn hinj, card_traces,
    anchorBlocks_length, anchorBlocks_length]
  rfl

/-- Concrete full-column mask outputs, decorated by their actual final-letter
row groups and shared initial sentinel, have the exact stated raw count. -/
theorem card_full_mask_row_shapes {k l : ℕ}
    (a : Fin k → ℕ) (b : Fin l → ℕ) (N M : ℕ)
    (ha : ∀ u, a u ≤ N) (hb : ∀ v, b v ≤ M) :
    ((mergeWords (anchorMask a N) (anchorMask b M)).image
      (fun w => withSentinel (lastBlock a 0) (lastBlock b 0)
        (decorate w (anchorBlocks a) (anchorBlocks b)))).card = stateCount a b := by
  rw [mergeWords_eq_traces, ones_anchorMask a N ha, ones_anchorMask b M hb]
  simpa only [anchorBlocks_length] using card_last_index_shapes a b

end GapShapes
