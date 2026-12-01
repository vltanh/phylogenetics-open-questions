import Agglomeration.Defs

namespace Agglomeration
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp] theorem mem_neighbors {s : Finset V} {v w : V} :
    w ∈ neighbors G s v ↔ w ∈ s ∧ G.Adj v w := by simp [neighbors]

@[simp] theorem mem_leaves {s : Finset V} {v : V} :
    v ∈ leaves G s ↔ v ∈ s ∧ (neighbors G s v).card ≤ 1 := by simp [leaves]

@[simp] theorem leaves_empty : leaves G (∅ : Finset V) = ∅ := by simp [leaves]

@[simp] theorem leaves_singleton (v : V) : leaves G {v} = {v} := by
  ext w
  rw [mem_leaves, Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro rfl
    simp [neighbors, Finset.filter_singleton]

@[simp] theorem enumerate_empty (k : ℕ) : enumerate G k ∅ = {[]} := by
  cases k <;> simp [enumerate]

@[simp] theorem dp_empty (k : ℕ) : dp G k ∅ = 1 := by
  cases k <;> simp [dp]

/-- The enumerator and the numerical recurrence agree exactly. -/
theorem card_enumerate (k : ℕ) (s : Finset V) :
    (enumerate G k s).card = dp G k s := by
  induction k generalizing s with
  | zero => by_cases hs : s = ∅ <;> simp [enumerate, dp, hs]
  | succ k ih =>
      by_cases hs : s = ∅
      · simp [hs]
      · rw [enumerate, if_neg hs, dp, if_neg hs, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2), ih]
        · intro v hv w hw hvw
          apply Finset.disjoint_left.mpr
          intro l hlv hlw
          obtain ⟨lv, _, rfl⟩ := Finset.mem_image.mp hlv
          obtain ⟨lw, _, heq⟩ := Finset.mem_image.mp hlw
          exact hvw (List.cons.inj heq |>.1).symm

/-- Every deletion list lists the input set once and has its cardinality as length. -/
theorem prunes_listing {s : Finset V} {l : List V} (h : Prunes G s l) :
    l.Nodup ∧ l.toFinset = s ∧ l.length = s.card := by
  induction l generalizing s with
  | nil => simp [Prunes] at h; simp [h]
  | cons v l ih =>
      obtain ⟨hv, ht⟩ := h
      obtain ⟨hvs, _⟩ := (mem_leaves G).mp hv
      obtain ⟨hn, he, hl⟩ := ih ht
      have hnot : v ∉ l := by
        intro hvl
        have : v ∈ s.erase v := by rw [← he]; simpa using hvl
        simpa using this
      refine ⟨List.nodup_cons.mpr ⟨hnot, hn⟩, ?_, ?_⟩
      · simpa [he, Finset.insert_erase hvs]
      · simpa only [List.length_cons, hl] using Finset.card_erase_add_one hvs

/-- This is a semantic correctness theorem, not a definition of the count. -/
theorem mem_enumerate_iff (k : ℕ) (s : Finset V) (l : List V) :
    l ∈ enumerate G k s ↔ Prunes G s l ∧ l.length ≤ k := by
  induction k generalizing s l with
  | zero =>
      by_cases hs : s = ∅ <;> cases l <;> simp [enumerate, hs, Prunes, leaves]
  | succ k ih =>
      by_cases hs : s = ∅
      · constructor
        · intro h; have : l = [] := by simpa [hs] using h
          simp [this, hs, Prunes]
        · rintro ⟨h, _⟩
          have hl := (prunes_listing G h).2.2
          have : l = [] := List.length_eq_zero_iff.mp (by simpa [hs] using hl)
          simp [this, hs]
      · cases l with
        | nil => simp [enumerate, hs, Prunes]
        | cons v l =>
            simp only [enumerate, if_neg hs, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · rintro ⟨w, hw, z, hz, heq⟩
              have hwv := (List.cons.inj heq).1
              have hzl := (List.cons.inj heq).2
              subst w; subst z
              obtain ⟨h, hk⟩ := (ih _ _).mp hz
              exact ⟨⟨hw, h⟩, by simpa using Nat.succ_le_succ hk⟩
            · rintro ⟨⟨hv, ht⟩, hk⟩
              exact ⟨v, hv, l, (ih _ _).mpr ⟨ht, by simpa using hk⟩, rfl⟩

/-- Local rank semantics and the actual removal process coincide. -/
theorem prunes_iff_local (s : Finset V) (l : List V) :
    Prunes G s l ↔ l.Nodup ∧ l.toFinset = s ∧ LocalOrder G l := by
  induction l generalizing s with
  | nil => simp [Prunes, LocalOrder, eq_comm]
  | cons v l ih =>
      constructor
      · intro h
        obtain ⟨hn, he, _⟩ := prunes_listing G h
        obtain ⟨hv, ht⟩ := h
        have hsub := ((Finset.card_le_one.mp ((mem_leaves G).mp hv).2))
        refine ⟨hn, he, ?_, (ih _).mp ht |>.2.2⟩
        intro u hu w hw hvu hvw
        apply hsub
        · simp only [mem_neighbors]; exact ⟨by rw [← he]; simp [hu], hvu⟩
        · simp only [mem_neighbors]; exact ⟨by rw [← he]; simp [hw], hvw⟩
      · rintro ⟨hn, he, hlocal, htail⟩
        have hvnot : v ∉ l := List.nodup_cons.mp hn |>.1
        have hvs : v ∈ s := by rw [← he]; simp
        have hto : l.toFinset = s.erase v := by rw [← he]; simp [hvnot]
        refine ⟨(mem_leaves G).mpr ⟨hvs, ?_⟩, (ih _).mpr ⟨hn.of_cons, hto, htail⟩⟩
        apply Finset.card_le_one.mpr
        intro u hu w hw
        obtain ⟨hus, hxu⟩ := (mem_neighbors G).mp hu
        obtain ⟨hws, hxw⟩ := (mem_neighbors G).mp hw
        have hu' : u ∈ l := by rw [← he] at hus; simpa [hxu.ne'] using hus
        have hw' : w ∈ l := by rw [← he] at hws; simpa [hxw.ne'] using hws
        exact hlocal u hu' w hw' hxu hxw

/-- The full count equals the cardinality of the valid rank listings. -/
theorem count_eq_card (s : Finset V) :
    count G s = (enumerate G s.card s).card := (card_enumerate G _ _).symm

/-- Extra fuel does not change the count once every possible vertex is listed. -/
theorem dp_stable {s : Finset V} {k : ℕ} (hk : s.card ≤ k) :
    dp G k s = count G s := by
  rw [← card_enumerate G, count_eq_card]
  congr 1
  ext l
  rw [mem_enumerate_iff, mem_enumerate_iff]
  constructor <;> rintro ⟨h, _⟩
  · exact ⟨h, by rw [(prunes_listing G h).2.2]⟩
  · exact ⟨h, by rw [(prunes_listing G h).2.2]; exact hk⟩

@[simp] theorem count_empty : count G (∅ : Finset V) = 1 := by simp [count, dp]

@[simp] theorem count_singleton (v : V) : count G {v} = 1 := by
  simp only [count, Finset.card_singleton, dp, Finset.singleton_ne_empty, if_false,
    leaves_singleton, Finset.sum_singleton, Finset.erase_singleton, dp_empty, if_true]

/-- Exact leaf-deletion recurrence for an arbitrary finite graph. -/
theorem count_recurrence {s : Finset V} (hs : s.Nonempty) :
    count G s = ∑ v ∈ leaves G s, count G (s.erase v) := by
  have hpos := Finset.card_pos.mpr hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold count
  rw [hk, dp, if_neg hs.ne_empty]
  apply Finset.sum_congr rfl
  intro v hv
  have hvs := (mem_leaves G).mp hv |>.1
  apply dp_stable G
  have := Finset.card_erase_of_mem hvs
  omega

end Agglomeration
