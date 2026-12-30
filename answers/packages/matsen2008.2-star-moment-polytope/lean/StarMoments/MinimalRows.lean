module

public import StarMoments.Join

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {ι : Type} [Fintype ι] {l : List (ι → ℝ)} {p q : ι → ℝ}

theorem active_mem {i : ι} : i ∈ active p ↔ 0 < p i := by simp [active]

theorem active_nonempty (hp : balanced l p) : (active p).Nonempty := by
  by_contra hn
  have hz : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ =>
    le_of_not_gt (fun h => hn ⟨i,active_mem.mpr h⟩))
  rw [hp.2.1] at hz
  exact one_pos.not_ge hz

def outside (p : ι → ℝ) (i : ι) : ℝ := if 0 < p i then 0 else 1

theorem pair_outside (hp : balanced l p) : pair p (outside p) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases (hp.1 i).eq_or_lt with hi | hi
  · rw [← hi,zero_mul]
  · simp [outside,hi]

theorem outside_gap (p : ι → ℝ) {R : Finset (ι → ℝ)}
    (hr : ∀ q ∈ R, balanced l q) (hn : ∀ q ∈ R, ¬ active q ⊆ active p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ R, δ ≤ pair q (outside p) := by
  by_cases hR : R.Nonempty
  · obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image R (fun q => pair q (outside p)) hR
    refine ⟨_,?_,hmin⟩
    have hq' := hr q hq
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hq'.1 i) (by unfold outside; split <;> norm_num)
    · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (hn q hq)
      rw [active_mem] at hi hi'
      exact ⟨i,Finset.mem_univ _,by simpa [outside,hi'] using hi⟩
  exact ⟨1,one_pos,fun q hq => (hR ⟨q,hq⟩).elim⟩

theorem pair_subtract (hp : balanced l p) (f : ι → ℝ) (δ : ℝ) :
    pair p (fun i => f i - δ) = pair p f - δ := by
  simp [pair,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2.1]

theorem elementary_present {R : Finset (ι → ℝ)} (hr : ∀ q ∈ R, balanced l q)
    (hc : ∀ f, passes R f → adjustable l f) (hp : elementary l p) : p ∈ R := by
  by_contra hn
  obtain ⟨δ,hδ,hgap⟩ := outside_gap p hr (fun q hq h => hn (hp.2 q (hr q hq) h ▸ hq))
  have hpass : passes R (fun i => outside p i - δ) := by
    intro q hq
    rw [pair_subtract (hr q hq)]
    exact sub_nonneg.mpr (hgap _ hq)
  have h := adjustable_nonneg (hc _ hpass) hp.1
  rw [pair_subtract hp.1,pair_outside hp.1] at h
  linarith

theorem cut_row (hp : balanced l p) (hq : balanced l q) (hsub : active q ⊆ active p)
    (hne : q ≠ p) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ r : ι → ℝ,
      balanced l r ∧ active r ⊂ active p ∧
      ∀ f, pair p f = t * pair q f + (1-t) * pair r f := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (active q) (fun j => p j / q j)
    (active_nonempty hq)
  let t := p i / q i
  have ht : 0 < t := div_pos (active_mem.mp (hsub hi)) (active_mem.mp hi)
  have hle (j) : t * q j ≤ p j := by
    rcases (hq.1 j).eq_or_lt with hz | hj
    · rw [← hz,mul_zero]
      exact hp.1 j
    · exact (le_div_iff₀ hj).mp (hmin j (active_mem.mpr hj))
  have ht1 : t < 1 := by
    by_contra! h
    have hw : ∀ j ∈ Finset.univ, q j ≤ p j := by
      intro j _
      exact (le_mul_of_one_le_left (hq.1 j) h).trans (hle j)
    apply hne
    funext j
    exact (Finset.sum_eq_sum_iff_of_le hw).mp (hq.2.1.trans hp.2.1.symm) j (Finset.mem_univ _)
  have hd := sub_pos.mpr ht1
  let r := fun j => (p j - t * q j) / (1 - t)
  have hr (j) : 0 ≤ r j := div_nonneg (sub_nonneg.mpr (hle j)) hd.le
  have hpair (f) : pair p f = t * pair q f + (1-t) * pair r f := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold r
    field_simp
    ring
  have hsum : ∑ j, r j = 1 := by
    simp only [r,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hp.2.1,hq.2.1,
      mul_one,div_self hd.ne']
  have hrb : balanced l r := by
    refine ⟨hr,hsum,?_⟩
    intro g hg
    have h := hpair g
    rw [hp.2.2 _ hg,hq.2.2 _ hg,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  refine ⟨t,ht,ht1,r,hrb,?_,hpair⟩
  have hs : active r ⊆ active p := by
    intro j hj
    rw [active_mem] at hj ⊢
    have h0 := (lt_div_iff₀ hd).mp hj
    linarith [mul_nonneg ht.le (hq.1 j)]
  apply (Finset.ssubset_iff_of_subset hs).mpr
  refine ⟨i,hsub hi,?_⟩
  simp [active_mem,r,t,div_mul_cancel₀ _ (active_mem.mp hi).ne']

theorem find_elementary (hp : balanced l p) :
    ∃ q, elementary l q ∧ active q ⊆ active p := by
  let P (k : ℕ) := ∃ q, balanced l q ∧ active q ⊆ active p ∧ (active q).card = k
  have he : ∃ k, P k := ⟨_,p,hp,Finset.Subset.refl _,rfl⟩
  obtain ⟨q,hq,hs,hc⟩ := Nat.find_spec he
  refine ⟨q,⟨hq,?_⟩,hs⟩
  intro r hr hrq
  by_contra hn
  obtain ⟨_,_,_,s,hb,hss,_⟩ := cut_row hq hr hrq hn
  have hm := Nat.find_min' he (show P (active s).card from
    ⟨s,hb,Finset.Subset.trans hss.1 hs,rfl⟩)
  exact (Finset.card_lt_card hss).not_ge (hc.le.trans hm)

theorem elementary_suffices (f : ι → ℝ) (he : ∀ q, elementary l q → 0 ≤ pair q f)
    (hp : balanced l p) : 0 ≤ pair p f := by
  induction hcard : (active p).card using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    obtain ⟨q,hq,hs⟩ := find_elementary hp
    by_cases hn : q = p
    · exact he _ (hn ▸ hq)
    obtain ⟨t,ht,ht1,r,hr,hss,hpair⟩ := cut_row hp hq.1 hs hn
    rw [hpair]
    exact add_nonneg (mul_nonneg ht.le (he q hq))
      (mul_nonneg (sub_nonneg.mpr ht1.le) (ih _ ((Finset.card_lt_card hss).trans_eq hcard) hr rfl))

theorem trim_iff {R : Finset (ι → ℝ)} (hr : ∀ q ∈ R, balanced l q)
    (hc : ∀ f, passes R f → adjustable l f) :
    p ∈ trim R ↔ elementary l p := by
  constructor
  · intro hp
    obtain ⟨hp,hmin⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,hs⟩ := find_elementary (hr _ hp)
    exact hmin q (elementary_present hr hc hq) hs ▸ hq
  · intro he
    exact Finset.mem_filter.mpr ⟨elementary_present hr hc he,fun q hq => he.2 _ (hr q hq)⟩

theorem unit_elementary (i : ι) : elementary [] (unitRow i) := by
  refine ⟨⟨fun j => ?_,by simp [unitRow],by simp⟩,?_⟩
  · unfold unitRow; split <;> norm_num
  · intro q hq hs
    have hz (j) (hne : j ≠ i) : q j = 0 := by
      apply le_antisymm _ (hq.1 j)
      apply le_of_not_gt
      intro hj
      have h := active_mem.mp (hs (active_mem.mpr hj))
      simp [unitRow,hne] at h
    have hi := hq.2.1
    rw [Fintype.sum_eq_single i hz] at hi
    funext j
    by_cases h : j = i
    · simp [unitRow,h,hi]
    · simp [unitRow,h,hz _ h]

/-- `lem:join` Trimming each intersection retains exactly the elementary tests. -/
theorem rows_spec (l : List (ι → ℝ)) :
    (∀ p, p ∈ rows l ↔ elementary l p) ∧
      ∀ f, passes (rows l) f ↔ adjustable l f := by
  induction l with
  | nil =>
    have hr : ∀ q ∈ rows ([] : List (ι → ℝ)), elementary [] q := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact unit_elementary i
    have hc : ∀ f : ι → ℝ, passes (rows []) f → adjustable [] f := by
      intro f hf i
      simpa [unit_pair] using hf _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact ⟨fun _ => ⟨hr _,elementary_present (fun _ h => (hr _ h).1) hc⟩,
      fun f => ⟨hc f,fun h _ hq => adjustable_nonneg h (hr _ hq).1⟩⟩
  | cons g l ih =>
    let R := joinRows g (rows l)
    have hr : ∀ q ∈ R, balanced (g :: l) q := join_balanced g
      (fun q h => ((ih.1 q).mp h).1)
    have hc : ∀ f, passes R f → adjustable (g :: l) f := by
      intro f hf
      obtain ⟨t,ht⟩ := feasible_shift hf
      exact ⟨t,(ih.2 _).mp ht⟩
    have he : ∀ q, q ∈ rows (g :: l) ↔ elementary (g :: l) q :=
      fun _ => trim_iff hr hc
    refine ⟨he,fun f => ⟨?_,fun hf q hq => adjustable_nonneg hf ((he q).mp hq).1⟩⟩
    intro hf
    exact hc f (fun q hq => elementary_suffices f (fun p hp => hf p ((he p).mpr hp)) (hr q hq))

end StarMoments
