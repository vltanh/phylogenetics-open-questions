import SimultaneousFactors.Algebra

noncomputable section
open scoped BigOperators

namespace SimultaneousFactors

lemma rank_one_within {κ : Type*} [Fintype κ] (x : ℕ → ℝ)
    (a b : κ → ℝ) (S : Finset ℕ) :
    within (fun i j => a j * x i + b j) S = (∑ j, (a j) ^ 2) * scatter x S := by
  simp only [within, energy, potential, ← Finset.sum_sub_distrib, scatter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact affine_coordinate x S (a j) (b j)

theorem rank_one_star {κ : Type*} [Fintype κ] (x : ℕ → ℝ)
    (a b : κ → ℝ) (U R : Finset ℕ) (hR : R ⊆ U) :
    starGain (fun i j => a j * x i + b j) U R =
      (∑ j, (a j) ^ 2) * (scatter x U - scatter x R) := by
  rw [star_scatter_identity _ _ _ hR, rank_one_within, rank_one_within]
  ring

lemma square_between (l y u c : ℝ) (hl : l ≤ y) (hu : y ≤ u) :
    (y - c) ^ 2 ≤ (l - c) ^ 2 ∨ (y - c) ^ 2 ≤ (u - c) ^ 2 := by
  by_cases h : c ≤ y
  · right
    nlinarith [sq_nonneg (u - y)]
  · left
    have hy : y ≤ c := le_of_lt (lt_of_not_ge h)
    nlinarith [sq_nonneg (y - l)]

lemma swap_scatter (x : ℕ → ℝ) (S : Finset ℕ) {a b : ℕ}
    (ha : a ∈ S) (hb : b ∉ S)
    (hd : (x b - scalarMean x S) ^ 2 ≤ (x a - scalarMean x S) ^ 2) :
    scatter x (insert b (S.erase a)) ≤ scatter x S := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hnew : (insert b (S.erase a)).Nonempty := Finset.insert_nonempty _ _
  have hb' : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have he := Finset.sum_erase_add S
    (fun i => (x i - scalarMean x S) ^ 2) ha
  calc
    scatter x (insert b (S.erase a)) ≤
        scalarCost x (insert b (S.erase a)) (scalarMean x S) :=
      scatter_le_cost x _ hnew _
    _ ≤ scalarCost x S (scalarMean x S) := by
      simp only [scalarCost, Finset.sum_insert hb']
      linarith
    _ = scatter x S := (scatter_eq_centered_cost x S hS).symm

lemma span_swap_min (S : Finset ℕ) (hS : S.Nonempty) (c : ℕ)
    (hac : S.min' hS < c) (hcb : c < S.max' hS) :
    span (insert c (S.erase (S.min' hS))) < span S := by
  let V := insert c (S.erase (S.min' hS))
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  have hlo : S.min' hS < V.min' hV := by
    have hv := V.min'_mem hV
    rcases Finset.mem_insert.mp hv with hv | hv
    · simpa [hv] using hac
    · have hne := (Finset.mem_erase.mp hv).1
      have hge := S.min'_le _ (Finset.mem_of_mem_erase hv)
      omega
  have hhi : V.max' hV ≤ S.max' hS := by
    apply V.max'_le _
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · simpa [hz] using hcb.le
    · exact S.le_max' _ (Finset.mem_of_mem_erase hz)
  have huv := V.min'_le_max' hV
  have hab := S.min'_le_max' hS
  change span V < span S
  simp only [span, dite_eq_left hV, dite_eq_left hS]
  change V.max' hV - V.min' hV < S.max' hS - S.min' hS
  omega

lemma span_swap_max (S : Finset ℕ) (hS : S.Nonempty) (c : ℕ)
    (hac : S.min' hS < c) (hcb : c < S.max' hS) :
    span (insert c (S.erase (S.max' hS))) < span S := by
  let V := insert c (S.erase (S.max' hS))
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  have hlo : S.min' hS ≤ V.min' hV := by
    apply V.le_min' _
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · simpa [hz] using hac.le
    · exact S.min'_le _ (Finset.mem_of_mem_erase hz)
  have hhi : V.max' hV < S.max' hS := by
    have hv := V.max'_mem hV
    rcases Finset.mem_insert.mp hv with hv | hv
    · simpa [hv] using hcb
    · have hne := (Finset.mem_erase.mp hv).1
      have hle := S.le_max' _ (Finset.mem_of_mem_erase hv)
      omega
  have huv := V.min'_le_max' hV
  have hab := S.min'_le_max' hS
  change span V < span S
  simp only [span, dite_eq_left hV, dite_eq_left hS]
  change V.max' hV - V.min' hV < S.max' hS - S.min' hS
  omega

/-- Theorem 6 (`thm:window`): a globally optimal residual is a consecutive sorted window.
Ties are allowed, and the statement includes `r = 1` and `r = n`. -/
theorem consecutive_window_optimal (x : ℕ → ℝ) (hx : Monotone x)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ a : ℕ, a + r ≤ n ∧ ∀ R ∈ candidates n r,
      scatter x (Finset.Ico a (a + r)) ≤ scatter x R := by
  classical
  let C := candidates n r
  have hC : C.Nonempty := by
    refine ⟨Finset.range r, ?_⟩
    change Finset.range r ∈ (Finset.range n).powersetCard r
    exact Finset.mem_powersetCard.mpr ⟨Finset.range_mono hrn, Finset.card_range r⟩
  obtain ⟨T, hT, hminT⟩ := C.exists_min_image (scatter x) hC
  let M := C.filter (fun S => scatter x S = scatter x T)
  have hM : M.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨hT, rfl⟩⟩
  obtain ⟨S, hSM, hminSpan⟩ := M.exists_min_image span hM
  have hSC : S ∈ C := (Finset.mem_filter.mp hSM).1
  have hST : scatter x S = scatter x T := (Finset.mem_filter.mp hSM).2
  have hsub : S ⊆ Finset.range n := (Finset.mem_powersetCard.mp hSC).1
  have hcard : S.card = r := (Finset.mem_powersetCard.mp hSC).2
  have hS : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hr)
  have hminS (R : Finset ℕ) (hR : R ∈ C) : scatter x S ≤ scatter x R := by
    rw [hST]
    exact hminT R hR
  have hfilled (c : ℕ) (hac : S.min' hS ≤ c) (hcb : c ≤ S.max' hS) : c ∈ S := by
    by_contra hc
    have hminmem : S.min' hS ∈ S := S.min'_mem hS
    have hmaxmem : S.max' hS ∈ S := S.max'_mem hS
    have hane : S.min' hS ≠ c := by
      intro he
      exact hc (he ▸ hminmem)
    have hbne : c ≠ S.max' hS := by
      intro he
      exact hc (he.symm ▸ hmaxmem)
    have hac' : S.min' hS < c := by omega
    have hcb' : c < S.max' hS := by omega
    have hcrange : c ∈ Finset.range n := by
      exact Finset.mem_range.mpr (lt_of_le_of_lt hcb (Finset.mem_range.mp (hsub hmaxmem)))
    have reject (z : ℕ) (hz : z ∈ S)
        (hcost : scatter x (insert c (S.erase z)) ≤ scatter x S)
        (hspan : span (insert c (S.erase z)) < span S) : False := by
      let V := insert c (S.erase z)
      have hc' : c ∉ S.erase z := fun h => hc (Finset.mem_of_mem_erase h)
      have hVcard : V.card = r := by
        dsimp [V]
        rw [Finset.card_insert_of_notMem hc', Finset.card_erase_of_mem hz, hcard]
        omega
      have hVsub : V ⊆ Finset.range n := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hi | hi
        · simpa [hi] using hcrange
        · exact hsub (Finset.mem_of_mem_erase hi)
      have hVC : V ∈ C := Finset.mem_powersetCard.mpr ⟨hVsub, hVcard⟩
      have hVeq : scatter x V = scatter x T := by
        exact (le_antisymm hcost (hminS V hVC)).trans hST
      have hVM : V ∈ M := Finset.mem_filter.mpr ⟨hVC, hVeq⟩
      exact (not_lt_of_ge (hminSpan V hVM)) hspan
    rcases square_between (x (S.min' hS)) (x c) (x (S.max' hS))
        (scalarMean x S) (hx hac) (hx hcb) with hleft | hright
    · exact reject _ hminmem (swap_scatter x S hminmem hc hleft)
        (span_swap_min S hS c hac' hcb')
    · exact reject _ hmaxmem (swap_scatter x S hmaxmem hc hright)
        (span_swap_max S hS c hac' hcb')
  have hinterval : S = Finset.Icc (S.min' hS) (S.max' hS) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    · intro hi
      exact hfilled i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hlen : S.max' hS + 1 - S.min' hS = r := by
    rw [hinterval, Nat.card_Icc] at hcard
    exact hcard
  have hab := S.min'_le_max' hS
  have hlength : S.min' hS + r = S.max' hS + 1 := by omega
  have hbound : S.min' hS + r ≤ n := by
    have hm := Finset.mem_range.mp (hsub (S.max'_mem hS))
    omega
  refine ⟨S.min' hS, hbound, ?_⟩
  intro R hR
  have hwindow : Finset.Ico (S.min' hS) (S.min' hS + r) = S := by
    calc
      _ = Finset.Icc (S.min' hS) (S.max' hS) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      _ = S := hinterval.symm
  rw [hwindow]
  exact hminS R hR

theorem rank_one_window_optimal {κ : Type*} [Fintype κ]
    (x : ℕ → ℝ) (hx : Monotone x) (a b : κ → ℝ)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ t : ℕ, t + r ≤ n ∧ ∀ R ∈ candidates n r,
      starGain (fun i j => a j * x i + b j) (Finset.range n) R ≤
      starGain (fun i j => a j * x i + b j) (Finset.range n) (Finset.Ico t (t + r)) := by
  obtain ⟨t, ht, hmin⟩ := consecutive_window_optimal x hx n r hr hrn
  have hW : Finset.Ico t (t + r) ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 ht)
  have hcoef : 0 ≤ ∑ j, (a j) ^ 2 := Finset.sum_nonneg fun j hj => sq_nonneg _
  refine ⟨t, ht, ?_⟩
  intro R hR
  have hsub : R ⊆ Finset.range n := (Finset.mem_powersetCard.mp hR).1
  rw [rank_one_star x a b _ _ hsub, rank_one_star x a b _ _ hW]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hmin R hR) _) hcoef

/-- Theorem 7 (`thm:greedy`): a strict five-taxon failure of greedy selection. -/
theorem strict_greedy_counterexample :
    uniqueRemoval exampleEffects {0, 1, 2, 3, 4} 4 ∧
    uniqueRemoval exampleEffects {0, 1, 2, 3} 3 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} = 152 / 15 ∧
    scalarStarGain exampleEffects 5 {2, 3, 4} = 54 / 5 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} <
      scalarStarGain exampleEffects 5 {2, 3, 4} := by
  norm_num [uniqueRemoval, removalGain, scalarStarGain, scatter, exampleEffects,
    Finset.sum_range_succ]

end SimultaneousFactors
