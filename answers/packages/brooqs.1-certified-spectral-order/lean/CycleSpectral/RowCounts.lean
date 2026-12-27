module

public import CycleSpectral.Defs

@[expose] public noncomputable section

open Finset

namespace CycleSpectral

variable {d : ℕ} {a b c e i j : Fin d}

lemma row_count_triples (x : Fin d) :
    (∑ S ∈ (univ : Finset (Fin d)).powersetCard 4,
        if x ∈ S then (1 : ℝ) else 0) = ((d-1).choose 3 : ℝ) := by
  rw [sum_boole]
  congr 1
  rw [← show ((univ.erase x).card).choose 3 = (d-1).choose 3 by simp,← card_powersetCard]
  refine card_bij (fun S _ => S.erase x) ?_ ?_ ?_
  · intro S h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),by
      rw [card_erase_of_mem hx,(mem_powersetCard.mp h).2]⟩
  · intro A ha B hb h
    simpa only [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2]
      using congrArg (insert x) h
  intro S h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  have hn : x ∉ S := fun h => notMem_erase _ _ (hs h)
  exact ⟨insert x S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩,erase_insert hn⟩

lemma sort_quad (h : a < b ∧ b < c ∧ c < e) :
    ({a,b,c,e} : Finset (Fin d)).sort (· ≤ ·) = [a,b,c,e] := by
  rw [sort_insert _ (by simp; omega) (by simp; omega),
    sort_insert _ (by simp; omega) (by simp; omega),
    sort_insert _ (by simp; omega) (by simp; omega)]
  simp

lemma ordered_four_sum (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    (g : Finset (Fin d) → ℝ)
    (hf : ∀ a b c e, f a b c e =
      if a < b ∧ b < c ∧ c < e then g {a,b,c,e} else 0) :
    (∑ a, ∑ b, ∑ c, ∑ e, f a b c e) = ∑ S ∈ univ.powersetCard 4, g S := by
  let T : Finset (Fin d × Fin d × Fin d × Fin d) := univ ×ˢ (univ ×ˢ (univ ×ˢ univ))
  let good := fun p : Fin d × Fin d × Fin d × Fin d =>
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2
  let U := fun p : Fin d × Fin d × Fin d × Fin d =>
    ({p.1,p.2.1,p.2.2.1,p.2.2.2} : Finset (Fin d))
  have hsum : (∑ a, ∑ b, ∑ c, ∑ e, f a b c e) =
      ∑ p ∈ T.filter good, g (U p) := by
    rw [sum_filter]
    simp only [T,sum_product,U,hf]
  rw [hsum]
  apply sum_bij (fun p _ => U p)
  · rintro ⟨a,b,c,e⟩ h
    have ho : a < b ∧ b < c ∧ c < e := (mem_filter.mp h).2
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    exact card_eq_four.mpr ⟨a,b,c,e,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩
  · rintro ⟨a,b,c,e⟩ h ⟨a',b',c',e'⟩ h' he
    have ho : a < b ∧ b < c ∧ c < e := (mem_filter.mp h).2
    have ho' : a' < b' ∧ b' < c' ∧ c' < e' := (mem_filter.mp h').2
    have hq := (sort_quad ho).symm.trans
      ((congrArg (fun s : Finset (Fin d) => s.sort (· ≤ ·)) he).trans (sort_quad ho'))
    simpa using hq
  · intro S h
    obtain ⟨a,b,c,e,he⟩ := List.length_eq_four.mp
      ((length_sort (· ≤ ·) (s := S)).trans (mem_powersetCard.mp h).2)
    have ho := S.sortedLT_sort
    rw [he] at ho
    have hh : a < b ∧ b < c ∧ c < e := by
      simp only [List.sortedLT_iff_pairwise,List.pairwise_cons,List.mem_cons,List.not_mem_nil] at ho
      grind
    refine ⟨(a,b,c,e),mem_filter.mpr ⟨by simp [T],hh⟩,?_⟩
    have he' := congrArg List.toFinset he
    simpa [U] using he'.symm
  exact fun _ _ => rfl

end CycleSpectral
