module

public import Bicomb.Restriction

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical BigOperators

/-- The alphabet of a marked order, including its separator. -/
def alphabet (x : Labels) : Finset (Option ℕ) := insert none (x.image some)

theorem history_seed_nodup (x : Labels) :
    (none :: (x.sort (· ≤ ·)).map some).Nodup := by
  exact List.nodup_cons.mpr ⟨by simp, (x.sort_nodup _).map (Option.some_injective _)⟩

theorem histories_nodup (x : Labels) : (histories x).Nodup :=
  List.nodup_permutations _ (history_seed_nodup x)

theorem histories_length (x : Labels) :
    (histories x).length = (x.card + 1).factorial := by
  simp [histories, List.length_permutations]

theorem mem_histories {w : Word} {x : Labels} :
    w ∈ histories x ↔ w.Nodup ∧ w.toFinset = alphabet x := by
  rw [histories, List.mem_permutations]
  have hs := history_seed_nodup x
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr hs, ?_⟩
    ext a
    simp only [List.mem_toFinset, h.mem_iff]
    simp [alphabet]
  · rintro ⟨hn, he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn hs (by
      rw [he]
      simp [alphabet, List.toFinset_map])

theorem markedWord_mem_histories {l r : List ℕ} {x : Labels} :
    markedWord l r ∈ histories x ↔
      l.Nodup ∧ r.Nodup ∧ Disjoint l.toFinset r.toFinset ∧ l.toFinset ∪ r.toFinset = x := by
  rw [mem_histories]
  have he : markedWord l r = (l.map some) ++ none :: r.reverse.map some := by
    simp [markedWord]
  rw [he, List.nodup_append, List.nodup_cons]
  constructor
  · rintro ⟨⟨hl, ⟨_, hr⟩, hd⟩, hx⟩
    refine ⟨List.Nodup.of_map some hl, List.nodup_reverse.mp (List.Nodup.of_map some hr), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hj
      exact hd (some i) (by simpa using hi) (some i) (by simpa using hj) rfl
    · ext i
      have hh := Finset.ext_iff.mp hx (some i)
      simpa [alphabet] using hh
  · rintro ⟨hl, hr, hd, rfl⟩
    refine ⟨⟨hl.map (Option.some_injective _), ⟨by simp,
      (List.nodup_reverse.mpr hr).map (Option.some_injective _)⟩, ?_⟩, ?_⟩
    · rintro a ha b hb rfl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact Finset.disjoint_left.mp hd (by simpa using hi : i ∈ l.toFinset) (by simpa using hb)
    · ext a
      cases a <;> simp [alphabet]

private theorem option_word_no_marker {u : Word} (hu : none ∉ u) :
    ∃ l : List ℕ, u = l.map some := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons a u ih =>
    cases a with
    | none => simp at hu
    | some i =>
      obtain ⟨l, rfl⟩ := ih (by simpa using hu)
      exact ⟨i :: l, rfl⟩

/-- Every history has a decomposition into disjoint bottom-first arms. -/
theorem history_arms {x : Labels} {w : Word} (hw : w ∈ histories x) :
    ∃ l r : List ℕ, w = markedWord l r ∧ l.Nodup ∧ r.Nodup ∧
      Disjoint l.toFinset r.toFinset ∧ l.toFinset ∪ r.toFinset = x := by
  obtain ⟨hn, he⟩ := mem_histories.mp hw
  have hm : none ∈ w := List.mem_toFinset.mp (by rw [he]; simp [alphabet])
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hnv, hd⟩ := List.nodup_append.mp hn
  obtain ⟨l, rfl⟩ := option_word_no_marker (show none ∉ u from
    fun h => hd none h none (by simp) rfl)
  obtain ⟨r, rfl⟩ := option_word_no_marker (List.nodup_cons.mp hnv).1
  have hw' : l.map some ++ none :: r.map some = markedWord l r.reverse := by simp [markedWord]
  exact ⟨l, r.reverse, hw', markedWord_mem_histories.mp (hw' ▸ hw)⟩

theorem history_restrict {x s : Labels} {w : Word}
    (hw : w ∈ histories x) (hs : s.Nonempty) (hsub : s ⊆ x) :
    restrictTree (tree w) s = tree (eraseTo w s) := by
  obtain ⟨l, r, rfl, _, _, _, h⟩ := history_arms hw
  rw [erase_markedWord, restrict_markedWord]
  rwa [h, Finset.inter_eq_right.mpr hsub]

theorem erase_history {x s : Labels} {w : Word} (hw : w ∈ histories x) (hsub : s ⊆ x) :
    eraseTo w s ∈ histories s := by
  obtain ⟨hn, he⟩ := mem_histories.mp hw
  refine mem_histories.mpr ⟨hn.filter _, ?_⟩
  ext a
  have hw' := Finset.ext_iff.mp he a
  cases a with
  | none => simpa [eraseTo, alphabet] using hw'
  | some i =>
    simp [alphabet] at hw'
    simp [eraseTo, alphabet, hw', and_iff_right_of_imp (show i ∈ s → i ∈ x from fun h => hsub h)]

/-- Each vertex label set in a binary tree is contained in its leaf set. -/
theorem binary_clusters {x : Labels} {h : Hierarchy} (hb : Binary x h) :
    h ∈ x.powerset.powerset := by
  rw [Finset.mem_powerset]
  induction hb with
  | leaf i => simp
  | @node x y a b _ _ _ ha hb =>
    intro u hu
    rw [Finset.mem_powerset]
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_powerset.mp (ha h)).trans Finset.subset_union_left
      · exact (Finset.mem_powerset.mp (hb h)).trans Finset.subset_union_right

theorem binary_root {x : Labels} {h : Hierarchy} (hb : Binary x h) : x ∈ h := by
  cases hb <;> simp [fork]

theorem binary_singleton {x : Labels} {h : Hierarchy} (hb : Binary x h) {i : ℕ} (hi : i ∈ x) :
    ({i} : Labels) ∈ h := by
  induction hb with
  | leaf j => simpa using hi
  | @node x y a b _ _ _ ha hb =>
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp ha hb)

theorem comb_append_leaf {l : List ℕ} (hl : l ≠ []) (i : ℕ) :
    comb (l ++ [i]) = fork l.toFinset {i} (comb l) {{i}} := by
  have hpos := List.length_pos_iff.mpr hl
  ext c
  simp only [comb, fork, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton, List.mem_toFinset, List.mem_append, List.mem_singleton,
    Finset.mem_Icc, List.length_append, List.length_singleton]
  constructor
  · rintro (⟨j, hj | rfl, rfl⟩ | ⟨k, ⟨hlo, hhi⟩, rfl⟩)
    · exact .inr (.inl (.inl ⟨j, hj, rfl⟩))
    · exact .inr (.inr rfl)
    · by_cases hk : k ≤ l.length
      · exact .inr (.inl (.inr ⟨k, ⟨hlo, hk⟩, by rw [List.take_append_of_le_length hk]⟩))
      · have hk' : k = l.length + 1 := by omega
        left
        rw [List.take_of_length_le (by simp [hk'])]
        simp
  · rintro (rfl | ((⟨j, hj, rfl⟩ | ⟨k, ⟨hlo, hhi⟩, rfl⟩) | rfl))
    · exact .inr ⟨l.length + 1, ⟨by omega, le_rfl⟩, by
        rw [List.take_of_length_le (by simp)]
        simp⟩
    · exact .inl ⟨j, .inl hj, rfl⟩
    · exact .inr ⟨k, ⟨hlo, by omega⟩, congrArg List.toFinset (List.take_append_of_le_length hhi)⟩
    · exact .inl ⟨i, .inr rfl, rfl⟩

theorem binary_comb {l : List ℕ} (hn : l.Nodup) (hl : l ≠ []) : Binary l.toFinset (comb l) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i ih =>
    by_cases h : l = []
    · subst l
      simpa [comb] using Binary.leaf i
    obtain ⟨hnl, _, hd⟩ := List.nodup_append.mp hn
    have hdis : Disjoint l.toFinset {i} := by
      rw [Finset.disjoint_singleton_right, List.mem_toFinset]
      exact fun hi => hd i hi i (by simp) rfl
    rw [comb_append_leaf h i, List.toFinset_append, show [i].toFinset = ({i} : Labels) by simp]
    exact Binary.node (ih hnl h) (Binary.leaf i) hdis

/-- Omitting an empty arm retains the root already present in the other arm. -/
theorem binary_history {x : Labels} {w : Word} (hx : x.Nonempty) (hw : w ∈ histories x) :
    Binary x (tree w) := by
  obtain ⟨l, r, rfl, hn, hm, hd, rfl⟩ := history_arms hw
  rw [tree_markedWord, arms]
  have hempty : comb [] = ∅ := by simp [comb]
  by_cases hl : l = []
  · subst l
    have hr : r ≠ [] := by rintro rfl; simp at hx
    have hb := binary_comb hm hr
    simpa [fork, hempty, Finset.insert_eq_of_mem (binary_root hb)] using hb
  by_cases hr : r = []
  · subst r
    have hb := binary_comb hn hl
    simpa [fork, hempty, Finset.insert_eq_of_mem (binary_root hb)] using hb
  exact Binary.node (binary_comb hn hl) (binary_comb hm hr) hd

end Bicomb
