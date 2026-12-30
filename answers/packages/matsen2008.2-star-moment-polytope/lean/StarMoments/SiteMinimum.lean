module

public import StarMoments.ThroughRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators
namespace StarMoments

variable {n : ℕ}

theorem site_normal_pair (r : Profile n) (t : Table n) :
    pair (siteNormal r) t = score r (fourier t) := by
  simp only [pair, siteNormal, score, fourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- `thm:symmetric` For a strictly positive law satisfying the Fourier equalities, the remaining rows suffice. -/
theorem positive_site_iff (hn : 3 ≤ n) (t : Table n)
    (ht : ∀ z, 0 < t z) (h : normalized (fourier t)) :
    closedCFN t ↔ ∀ r ∈ positiveRows n, 0 ≤ pair (siteNormal r) t := by
  simp only [closed_iff_halfspaces, fullHalfspaces, h, true_and, site_normal_pair]
  constructor
  · intro hall r hr
    exact hall r (Finset.mem_filter.mp hr).1
  intro hall r hr
  by_cases hs : r ∈ positiveRows n
  · exact hall r hs
  have ha : r ∈ automaticRows n := Finset.mem_sdiff.mpr ⟨hr,hs⟩
  obtain ⟨z,hz,rfl⟩ := (automatic_rows_iff hn r).mp ha
  exact ((mul_pos_iff_of_pos_left (site_total_positive z)).mp
    ((automatic_site_score z hz t h).trans_gt (ht z))).le

theorem pad_table_tests {I J : Type} [Fintype I] [Fintype J] (c : I → Table n)
    (h : Fintype.card I ≤ Fintype.card J) :
    ∃ d : J → Table n, ∀ t, (∀ i, 0 ≤ pair (c i) t) ↔ ∀ j, 0 ≤ pair (d j) t := by
  obtain ⟨f⟩ : Nonempty (I ↪ J) := Function.Embedding.nonempty_of_card_le h
  let d (j : J) := if he : ∃ i, f i = j then c he.choose else 0
  refine ⟨d, fun t => ⟨?_,?_⟩⟩
  · intro ht j
    unfold d
    split
    · exact ht _
    · simp [pair]
  · intro ht i
    have he : ∃ k, f k = f i := ⟨i,rfl⟩
    have hh := ht (f i)
    rwa [show d (f i) = c i by unfold d; rw [dite_eq_left he, f.injective he.choose_spec]] at hh

/-- `thm:symmetric` The size of the remaining family is the exact minimum on positive symmetric laws. -/
theorem normalized_site_minimum {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card ≤ Fintype.card T + (2^(n-1) - 1) := by
  rw [← positive_rows_card hn, Nat.add_le_add_iff_right]
  constructor
  · rintro ⟨c,b,h⟩
    exact (positive_site_count hn c b h).trans (Finset.card_le_univ _)
  intro h
  obtain ⟨d,hd⟩ := pad_table_tests (J := T)
    (fun r : positiveRows n => siteNormal r.val) (by rwa [Fintype.card_coe])
  refine ⟨d, fun _ => 0, ?_⟩
  intro t ht hq
  rw [positive_site_iff hn _ ht hq, ← hd t]
  exact ⟨fun h r => h _ r.property,fun h r hr => h ⟨r,hr⟩⟩

end StarMoments
