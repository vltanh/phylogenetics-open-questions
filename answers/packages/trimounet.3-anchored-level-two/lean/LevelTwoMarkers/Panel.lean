module

public import LevelTwoMarkers.PanelDefs
public import LevelTwoMarkers.Rank
public import LevelTwoMarkers.Lists

@[expose] public section

namespace LevelTwoMarkers

open Finset
variable {L Q : Type} [DecidableEq L] {B q : Finset L}
  {x y : L} {queries : Q → Finset L}

lemma terminal_word (hxy : x ≠ y) (hx : x ∈ B) (hy : y ∈ B) :
    wordOn B ((B \ {x,y}).toList ++ [x,y]) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨nodup_toList _,by simp [hxy],?_⟩
    intro a ha b hb hab
    subst b
    exact (mem_sdiff.mp (mem_toList.mp ha)).2 (by simpa using hb)
  · intro a
    by_cases h : a = x
    · simp [h,hx]
    by_cases k : a = y
    · simp [k,hy]
    simp [h,k]

lemma hidden_terminal (t : List L) (h : ¬(¬ q ⊆ B ∧ x ∈ q ∧ y ∈ q)) :
    indist B q (t ++ [x,y]) (t ++ [y,x]) := by
  by_cases hu : x ∈ q ∧ y ∈ q
  · have hs : q ⊆ B := by by_contra hh; exact h ⟨hh,hu⟩
    exact Or.inr ⟨hs,keepWord q t,x,y,by simp [keepWord,projectSide,hu.1,hu.2],
      by simp [keepWord,projectSide,hu.1,hu.2]⟩
  · have hm : decide (x ∈ q) = false ∨ decide (y ∈ q) = false := by
      simp only [decide_eq_false_iff_not]
      exact not_and_or.mp hu
    exact Or.inl (by simpa only [List.append_nil,keepWord] using
      (omitted_adjacent_swap_is_invisible (fun a => decide (a ∈ q)) t [] x y hm))

lemma pair_in (hx : x ∈ B) (hy : y ∈ B) : ({x,y} : Finset L) ⊆ B := by
  intro z h
  rcases mem_insert.mp h with rfl|h
  · exact hx
  rw [mem_singleton.mp h]
  exact hy

lemma covers_needed (hs : Separates B queries) : Covers B queries := by
  intro pair hp
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  have hx := hsub (mem_insert_self x _)
  have hy := hsub (mem_insert_of_mem (mem_singleton_self y))
  by_contra he
  let t := (B \ {x,y}).toList
  have hu : wordOn B (t ++ [y,x]) := by
    simpa only [pair_comm y x,t] using terminal_word hxy.symm hy hx
  have hd := hs _ _ (terminal_word hxy hx hy) hu (by
    intro i
    apply hidden_terminal
    rintro ⟨hq,hu,hv⟩
    apply he
    refine ⟨i,mem_powersetCard.mpr ⟨?_,hc⟩⟩
    rw [visible,ite_eq_right hq]
    exact subset_inter hsub (pair_in hu hv))
  exact hxy (List.cons.inj (List.append_cancel_left hd)).1

lemma panel_extract (xs : List L) (hx : x ∈ q) (hy : y ∈ q) :
    projectSide (comparisonPair x y) (keepWord q xs) =
      projectSide (comparisonPair x y) xs := by
  unfold projectSide keepWord
  rw [show projectSide = @List.filter L from rfl,List.filter_filter]
  refine List.filter_congr ?_
  intro a _
  by_cases ha : a = x ∨ a = y
  · rcases ha with rfl|rfl <;> simp_all [comparisonPair]
  simp [comparisonPair,ha]

lemma ordered_self (xs : List L) (hn : xs.Nodup) :
    xs.Pairwise fun a b => xs.idxOf a ≤ xs.idxOf b := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [hn.idxOf_getElem i hi,hn.idxOf_getElem j hj]
  exact h.le

lemma covers_enough (hc : Covers B queries) : Separates B queries := by
  intro xs ys hx hy h
  have hp := (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr
    (fun x => (hx.2 _).trans (hy.2 _).symm)
  refine List.Perm.eq_of_pairwise ?_ ?_ (ordered_self ys hy.1) hp
  · exact fun a b _ hb ha hc =>
      ((List.idxOf_inj hb).mp (le_antisymm hc ha)).symm
  · refine List.Pairwise.imp_of_mem ?_ (ordered_self xs hx.1)
    intro a b ha hb hab
    by_cases he : a = b
    · simp [he]
    have hu := (hx.2 _).mp ha
    have hv := (hx.2 _).mp hb
    obtain ⟨i,hi⟩ := hc {a,b} (mem_powersetCard.mpr
      ⟨pair_in hu hv,card_pair he⟩)
    have hs := (mem_powersetCard.mp hi).1
    have hq : ¬ queries i ⊆ B := by
      intro hq
      simpa [visible,hq] using hs (mem_insert_self a _)
    rw [visible,ite_eq_right hq] at hs
    have h₁ := (mem_inter.mp (hs (mem_insert_self a _))).2
    have h₂ := (mem_inter.mp (hs (mem_insert_of_mem (mem_singleton_self b)))).2
    have hk := (h i).resolve_right fun ht => hq ht.1
    rw [← pair_rank ys a b hy.1 (hp.subset ha) (hp.subset hb) he,
      ← panel_extract ys h₁ h₂,← hk,panel_extract xs h₁ h₂,
      pair_rank xs a b hx.1 ha hb he]
    exact hab

theorem panel_iff {L Q : Type} [DecidableEq L] (B : Finset L)
    (queries : Q → Finset L) : Separates B queries ↔ Covers B queries := by
  exact ⟨covers_needed,covers_enough⟩

theorem panel_bound {L Q : Type} [DecidableEq L] [Fintype Q] (B : Finset L)
    (queries : Q → Finset L) (k : ℕ) (small : ∀ i, (queries i).card ≤ k + 1)
    (hs : Separates B queries) :
    Nat.choose B.card 2 ≤ Nat.choose k 2 * Fintype.card Q := by
  have hcap (i) : (visible B (queries i)).card ≤ k := by
    unfold visible
    split
    · simp
    next h =>
      have hlt : B ∩ queries i ⊂ queries i :=
        ⟨inter_subset_right,fun h' => h (h'.trans inter_subset_left)⟩
      exact Nat.lt_succ_iff.mp ((card_lt_card hlt).trans_le (small i))
  have hcov : eligiblePairs B ⊆ univ.biUnion (fun i => eligiblePairs (visible B (queries i))) := by
    intro pair hp
    obtain ⟨i,hi⟩ := (panel_iff B queries).mp hs pair hp
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  calc
    Nat.choose B.card 2 = (eligiblePairs B).card := by simp [eligiblePairs]
    _ ≤ _ := card_le_card hcov
    _ ≤ ∑ i, (eligiblePairs (visible B (queries i))).card := card_biUnion_le
    _ ≤ ∑ _i : Q, Nat.choose k 2 := by
      refine sum_le_sum ?_
      intro i _
      rw [eligiblePairs,card_powersetCard]
      exact Nat.choose_le_choose 2 (hcap i)
    _ = _ := by simp [Nat.mul_comm]

end LevelTwoMarkers
