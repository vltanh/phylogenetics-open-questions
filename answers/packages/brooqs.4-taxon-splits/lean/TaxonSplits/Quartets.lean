module

public import TaxonSplits.Pairs

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

abbrev active (s : Split n) (i j k l : Fin n) :=
  (({i,j,k,l} : Finset (Fin n)) ∩ s.val).card = 2

lemma mem_other : k ∈ other i j ↔ i ≠ k ∧ j ≠ k := by
  simp [other,ne_comm,and_comm]

lemma mem_opp : i ∈ opposite s ↔ i ∉ s.val := by simp [opposite]

lemma active_cases (s : Split n) (h : i ≠ j) (hk : k ∈ other i j)
    (hl : l ∈ other i j) (hkl : k ≠ l) :
    active s i j k l ↔
      if i ∈ s.val ∧ j ∈ s.val then k ∈ opposite s ∧ l ∈ opposite s
      else if i ∉ s.val ∧ j ∉ s.val then k ∈ s.val ∧ l ∈ s.val
      else ¬ (k ∈ s.val ↔ l ∈ s.val) := by
  obtain ⟨hik,hjk⟩ := mem_other.mp hk
  obtain ⟨hil,hjl⟩ := mem_other.mp hl
  by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val <;>
    by_cases h₁ : k ∈ s.val <;> by_cases h₂ : l ∈ s.val <;>
    simp [active,mem_opp,hi,hj,h₁,h₂,singleton_inter_of_notMem,h,hik,hjk,hil,hjl,hkl]

lemma incompatible_cross {x y u v : Fin n}
    (hx : x ∈ s.val) (hy : y ∈ s.val) (hu : u ∉ s.val) (hv : v ∉ s.val)
    (ha : ¬(x ∈ t.val ↔ y ∈ t.val)) (hb : ¬(u ∈ t.val ↔ v ∈ t.val)) :
    ¬ Compatible s t := by
  have hh {x y : Fin n} (h : ¬(x ∈ t.val ↔ y ∈ t.val)) :
      (x ∈ t.val ∨ y ∈ t.val) ∧ (x ∈ opposite t ∨ y ∈ opposite t) := by
    simp only [mem_opp]; tauto
  have hem {x y : Fin n} {a b : Finset (Fin n)} (h : x ∈ a) (h' : y ∈ a)
      (h'' : x ∈ b ∨ y ∈ b) : (a ∩ b).card ≠ 0 := by
    apply ne_of_gt
    apply card_pos.mpr
    rcases h'' with ha|hb
    · exact ⟨x,mem_inter.mpr ⟨h,ha⟩⟩
    exact ⟨y,mem_inter.mpr ⟨h',hb⟩⟩
  have hu' := mem_opp.mpr hu
  have hv' := mem_opp.mpr hv
  exact fun h => h.elim (hem hx hy (hh ha).1) fun h => h.elim (hem hx hy (hh ha).2)
    fun h => h.elim (hem hu' hv' (hh hb).1) (hem hu' hv' (hh hb).2)

lemma coherent (h : i ≠ j) (hk : k ∈ other i j) (hl : l ∈ other i j) (hkl : k ≠ l)
    (hc : Compatible s t) (hs : active s i j k l) (ht : active t i j k l)
    (hi : splitType s i j) : splitType t i j := by
  by_contra hn
  rw [active_cases s h hk hl hkl] at hs
  rw [active_cases t h hk hl hkl] at ht
  have ht' : ¬(k ∈ t.val ↔ l ∈ t.val) := by
    split_ifs at ht with ha hb
    · exact (hn (iff_of_true ha.1 ha.2)).elim
    · exact (hn (iff_of_false hb.1 hb.2)).elim
    exact ht
  by_cases hi' : i ∈ s.val
  · have hj := hi.mp hi'
    simp only [hi',hj,true_and,↓reduceIte,mem_opp] at hs
    exact incompatible_cross hi' hj hs.1 hs.2 hn ht' hc
  have hj := mt hi.mpr hi'
  simp only [hi',hj,false_and,not_false_eq_true,true_and,↓reduceIte] at hs
  exact incompatible_cross hs.1 hs.2 hi' hj ht' hn hc

def contribution (s : Split n) (i j k l : Fin n) : ℝ :=
  if active s i j k l then (if splitType s i j then 2/3 else -1/3) else 0

lemma pair_congr (a : Finset (Fin n)) (f g : Fin n → Fin n → ℝ)
    (h : ∀ x ∈ a, ∀ y ∈ a, x < y → f x y = g x y) : pairs a f = pairs a g := by
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  split
  · exact h x hx y hy ‹_›
  rfl

lemma coefficient_count (s : Split n) (h : i ≠ j) :
    pairs (other i j) (contribution s i j) = coefficient s i j := by
  unfold coefficient
  simp only [h,↓reduceIte]
  split_ifs with hi hj
  · have he : other i j ∩ opposite s = opposite s := by
      ext x
      rw [mem_inter,mem_other,mem_opp]
      exact and_iff_right_of_imp fun hx => ⟨fun e => hx (e ▸ hi.1),fun e => hx (e ▸ hi.2)⟩
    refine (pair_congr _ _ (fun k l => if k ∈ opposite s ∧ l ∈ opposite s then 2/3 else 0)
      ?_).trans ?_
    · intro k hk l hl hkl
      simp [contribution,active_cases s h hk hl hkl.ne,hi,splitType]
    rw [pair_same,he]
    ring
  · have he : other i j ∩ s.val = s.val := by
      ext x
      rw [mem_inter,mem_other]
      exact and_iff_right_of_imp fun hx => ⟨fun e => hj.1 (e.symm ▸ hx),fun e => hj.2 (e.symm ▸ hx)⟩
    refine (pair_congr _ _ (fun k l => if k ∈ s.val ∧ l ∈ s.val then 2/3 else 0) ?_).trans ?_
    · intro k hk l hl hkl
      simp [contribution,active_cases s h hk hl hkl.ne,hj.1,hj.2,splitType]
    rw [pair_same,he]
    ring
  have hc (a : Finset (Fin n)) (ha : ¬(i ∈ a ↔ j ∈ a)) :
      (other i j ∩ a).card = a.card - 1 := by
    by_cases hi : i ∈ a
    · have hj : j ∉ a := fun hj => ha (iff_of_true hi hj)
      rw [show other i j ∩ a = a.erase i by
        ext x; rw [mem_inter,mem_other,mem_erase]; grind,card_erase_of_mem hi]
    have hj : j ∈ a := Classical.byContradiction fun hj => ha (iff_of_false hi hj)
    rw [show other i j ∩ a = a.erase j by
      ext x; rw [mem_inter,mem_other,mem_erase]; grind,card_erase_of_mem hj]
  have hn : ¬ splitType s i j := by unfold splitType; tauto
  refine (pair_congr _ _ (fun k l => if ¬(k ∈ s.val ↔ l ∈ s.val) then -1/3 else 0)
    ?_).trans ?_
  · intro k hk l hl hkl
    simp only [contribution,active_cases s h hk hl hkl.ne,hi,hj,hn,↓reduceIte]
  rw [pair_cross,hc s.val hn,show other i j \ s.val = other i j ∩ opposite s by
    ext x; simp [mem_opp],hc (opposite s) (by simp only [mem_opp]; exact fun h => hn (not_iff_not.mp h))]
  ring

end TaxonSplitsProof
