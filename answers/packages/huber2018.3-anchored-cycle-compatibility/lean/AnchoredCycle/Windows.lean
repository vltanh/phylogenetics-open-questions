module

public import AnchoredCycle.WindowDefs

@[expose] public section

namespace AnchoredCycle.Window

open Finset
variable {α : Type*} [DecidableEq α]

@[simp] theorem cut_support (a b c d : α) (i j : Bool) :
    support (cutQ a b c d i j) = {a,b,c,d} := by
  simp [support, cutQ, insert_union]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

@[simp] theorem cycle_support (a b c d : α) :
    support (.cyclic (cycleQ a b c d)) = {a,b,c,d} := rfl

variable {F : Finset (Qnet α)} {Y U : Finset α}

@[simp] theorem mem_restrict {q : Qnet α} :
    q ∈ restrictTo Y F ↔ q ∈ F ∧ support q ⊆ Y := mem_filter

theorem restrict_legal (h : Legal F) (Y : Finset α) : Legal (restrictTo Y F) := by
  refine ⟨fun q hq r hr => h.1 q (mem_restrict.mp hq).1 r (mem_restrict.mp hr).1, ?_⟩
  rcases h.2 with ⟨h₁,h₂,h₃⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d e hn s t u hp hq
    simp only [mem_restrict, cut_support, insert_subset_iff, singleton_subset_iff] at hp hq ⊢
    exact ⟨h₁ a b c d e hn s t u hp.1 hq.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hq.2.2.2.2⟩
  · intro a b c d e hn s hp hq
    simp only [mem_restrict, cut_support, cycle_support, insert_subset_iff,
      singleton_subset_iff] at hp hq ⊢
    refine ⟨h₂ a b c d e hn s hp.1 ?_, hp.2.1, ?_, hp.2.2.2⟩
    · exact hq.imp And.left (Or.imp And.left And.left)
    · rcases hq with hq | hq | hq
      · exact hq.2.2.2.1
      · exact hq.2.2.2.2
      · exact hq.2.2.1
  · intro a b c d e hn hp hq
    simp only [mem_restrict, cycle_support, insert_subset_iff, singleton_subset_iff] at hp hq ⊢
    exact ⟨h₃ a b c d e hn hp.1 hq.1, hp.2.1, hp.2.2.1, hp.2.2.2.2, hq.2.1⟩

theorem five_window (h : ∀ Y ⊆ U, Y.card ≤ 5 → Legal (restrictTo Y F))
    {a b c d e : α} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (he : e ∈ U) :
    QnetClosed (restrictTo {a,b,c,d,e} F) := by
  refine (h {a,b,c,d,e} (by simp [insert_subset_iff, ha, hb, hc, hd, he]) ?_).2
  have hl : ({a,b,c,d,e} : Finset α) = [a,b,c,d,e].toFinset := by simp
  rw [hl]
  exact List.toFinset_card_le _

/-- `lem:windows` Local rules and consistency have witnesses on at most five taxa. -/
theorem legal_iff_windows (hF : ∀ q ∈ F, support q ∈ U.powersetCard 4) :
    Legal F ↔ ∀ Y ⊆ U, Y.card ≤ 5 → Legal (restrictTo Y F) := by
  refine ⟨fun h Y _ _ => restrict_legal h Y, ?_⟩
  intro h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq r hr t ht
    obtain ⟨hsq, hcq⟩ := mem_powersetCard.mp (hF _ hq)
    obtain ⟨hsr, hcr⟩ := mem_powersetCard.mp (hF _ hr)
    have hh := mem_powersetCard.mp ht
    have hj := card_union_add_card_inter (support q) (support r)
    have hk := card_le_card hh.1
    have hw := h _ (union_subset hsq hsr) (by omega)
    exact hw.1 q (mem_restrict.mpr ⟨hq, subset_union_left⟩)
      r (mem_restrict.mpr ⟨hr, subset_union_right⟩) t ht
  · intro a b c d e hn s t u hp hq
    have ap := (mem_powersetCard.mp (hF _ hp)).1
    have aq := (mem_powersetCard.mp (hF _ hq)).1
    simp only [cut_support, insert_subset_iff, singleton_subset_iff] at ap aq
    have z := five_window h ap.1 ap.2.1 ap.2.2.1 ap.2.2.2 aq.2.2.2
    exact (mem_restrict.mp (z.1 a b c d e hn s t u (by simp [insert_subset_iff, hp]) (by simp [hq]))).1
  · intro a b c d e hn s hp hq
    have ap := (mem_powersetCard.mp (hF _ hp)).1
    simp only [cut_support, insert_subset_iff, singleton_subset_iff] at ap
    have he : e ∈ U := by
      rcases hq with hq | hq | hq <;> exact (mem_powersetCard.mp (hF _ hq)).1 (by simp)
    have z := five_window h ap.1 ap.2.1 ap.2.2.1 ap.2.2.2 he
    exact (mem_restrict.mp (z.2.1 a b c d e hn s (by simp [insert_subset_iff, hp]) (by simpa [insert_subset_iff] using hq))).1
  · intro a b c d e hn hp hq
    have ap := (mem_powersetCard.mp (hF _ hp)).1
    have aq := (mem_powersetCard.mp (hF _ hq)).1
    simp only [cycle_support, insert_subset_iff, singleton_subset_iff] at ap aq
    have z := five_window h ap.1 ap.2.1 ap.2.2.1 ap.2.2.2 aq.1
    exact (mem_restrict.mp (z.2.2 a b c d e hn (by simp [insert_subset_iff, hp]) (by simp [insert_subset_iff, hq]))).1

end AnchoredCycle.Window
