module

public import ConfidenceNetworks.GroupedDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem peers_size (hn : 0 < n) : (peers n).card = n - 1 := by
  have eq : peers n = univ.erase (base hn) := by
    ext b
    simp [peers, base, Fin.ext_iff]
  simp [eq]

theorem le_orderValue (x : Fin n → ℝ) {k : ℕ} (hk : 0 < k) (hl : k < n) (t : ℝ) :
    t ≤ orderValue x k ↔ ((peers n).filter fun b => x b < t).card < k := by
  have hn : 0 < n := lt_trans hk hl
  have hp : (peers n).Nonempty := card_pos.mp (by rw [peers_size hn]; omega)
  let P := {q : ℝ | k ≤ ((peers n).filter fun b => x b ≤ q).card}
  have hP : P.Nonempty := by
    obtain ⟨d, _, hd⟩ := exists_max_image _ x hp
    refine ⟨x d, ?_⟩
    change k ≤ ((peers n).filter fun b => x b ≤ x d).card
    rw [filter_true_of_mem hd, peers_size hn]
    omega
  have hb : BddBelow P := by
    obtain ⟨d, _, hd⟩ := exists_min_image _ x hp
    refine ⟨x d, fun q hq => ?_⟩
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le hk hq)
    exact (hd i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2
  constructor
  · intro h
    by_contra! hc
    obtain ⟨d, hd, hm⟩ := exists_max_image _ x (card_pos.mp (lt_of_lt_of_le hk hc))
    have he : x d ∈ P := by
      refine le_trans hc (card_le_card fun i hi => ?_)
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hm i hi⟩
    exact (mem_filter.mp hd).2.not_ge (h.trans (csInf_le hb he))
  · intro hc
    apply le_csInf hP
    intro q hq
    by_contra! h
    refine hc.not_ge (le_trans hq (card_le_card fun i hi => ?_))
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_lt h⟩

theorem cut_peers (x y : Fin n → ℝ) (h : ∀ b ∈ peers n, x b = y b) (k : ℕ) :
    cut x k = cut y k := by
  have hf (q : ℝ) : ((peers n).filter fun b => x b ≤ q) =
      (peers n).filter fun b => y b ≤ q :=
    filter_congr fun b hb => by rw [h b hb]
  simp only [cut, orderValue, hf]

theorem cut_nonneg (x : Fin n → ℝ) (hx : ∀ b, 0 ≤ x b) {k : ℕ} (hl : k < n) :
    0 ≤ cut x k := by
  unfold cut
  split
  · exact le_rfl
  · next h =>
    rw [le_orderValue x (Nat.pos_of_ne_zero h) hl]
    simp [not_lt.mpr (hx _), Nat.pos_of_ne_zero h]

theorem measurable_count (I : Finset (Fin n)) {x : Ω → Fin n → ℝ} (mx : Measurable x)
    {f : Ω → ℝ} (mf : Measurable f) :
    Measurable (fun ω => (I.filter fun b => x ω b < f ω).card) := by
  simp only [card_filter]
  refine I.measurable_sum fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_pi_iff.mp mx i) mf

theorem cut_measurable {k : ℕ} (hl : k < n) : Measurable (fun x : Fin n → ℝ => cut x k) := by
  unfold cut
  split
  · exact measurable_const
  · next hk =>
    apply measurable_of_Ici
    intro t
    simp only [Set.preimage, Set.mem_Ici, le_orderValue _ (Nat.pos_of_ne_zero hk) hl]
    exact measurableSet_lt (measurable_count _ measurable_id measurable_const) measurable_const

def rank (x : Fin n → ℝ) (b : Fin n) := (univ.filter fun i => x i < x b).card

theorem rank_lt (x : Fin n → ℝ) (b : Fin n) : rank x b < n := by
  have hc : (univ.filter fun i => x i < x b) ⊂ univ :=
    ⟨subset_univ _, fun h => (mem_filter.mp (h (mem_univ b))).2.false⟩
  simpa [rank] using card_lt_card hc

theorem cut_rank (x : Fin n → ℝ) (hn : 0 < n) (h : 0 < x (base hn)) {k : ℕ} (hl : k < n) :
    x (base hn) ≤ cut x k ↔ rank x (base hn) < k := by
  by_cases hk : k = 0
  · simp [cut, hk, h.not_ge]
  have he : ((peers n).filter fun i => x i < x (base hn)) =
      (univ.filter fun i => x i < x (base hn)) := by
    ext i
    simp only [peers, mem_filter, mem_univ, true_and]
    refine and_iff_right_of_imp fun he hzero => ?_
    have hi : i = base hn := Fin.ext hzero
    exact he.ne (congrArg x hi)
  rw [cut, ite_eq_right hk, le_orderValue x (by omega) hl, he]
  rfl

theorem rank_mono (x : Fin n → ℝ) {b d : Fin n} (h : x b < x d) : rank x b < rank x d := by
  refine card_lt_card ⟨(fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans h⟩), fun he => ?_⟩
  exact (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ b, h⟩))).2.false

theorem rank_card (x : Fin n → ℝ) (hx : Function.Injective x) {k : ℕ} (hk : k ≤ n) :
    (univ.filter fun b => rank x b < k).card = k := by
  let r : Fin n → Fin n := fun b => ⟨rank x b, rank_lt x b⟩
  have hi : Function.Injective r := by
    intro b d he
    have h : rank x b = rank x d := congrArg Fin.val he
    rcases lt_trichotomy (x b) (x d) with hl | he | hg
    · exact False.elim ((rank_mono x hl).ne h)
    · exact hx he
    · exact False.elim ((rank_mono x hg).ne h.symm)
  have hs := Finite.surjective_of_injective hi
  have he : (univ.filter fun b => rank x b < k).image r = univ.filter fun b : Fin n => b.val < k := by
    ext b
    obtain ⟨d, rfl⟩ := hs b
    simp [hi.eq_iff, r]
  rw [← card_image_of_injective _ hi, he]
  rcases lt_or_eq_of_le hk with ht | rfl
  · have H : (univ.filter fun b : Fin n => b.val < k) = Iio (⟨k, ht⟩ : Fin n) := by
      ext b
      simp [Fin.lt_def]
    rw [H, Fin.card_Iio]
  · simp

theorem rank_perm (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (b : Fin n) :
    rank (x ∘ e) b = rank x (e b) := by
  simp only [rank, card_filter, Function.comp_apply]
  exact Equiv.sum_comp e (fun i => if x i < x (e b) then 1 else (0 : ℕ))

end ConfidenceNetworks
