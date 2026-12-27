import WeightedCluster.Moves

namespace WeightedCluster

private theorem sum_diff_single {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℝ) (i : α) (h : ∀ r, r ≠ i → f r = g r) :
    (∑ r, f r) - (∑ r, g r) = f i - g i := by
  have hrest : (∑ r ∈ Finset.univ.erase i, f r) =
      ∑ r ∈ Finset.univ.erase i, g r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact h r (Finset.mem_erase.mp hr).1
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
  linarith

theorem nni_bad_bound {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U) :
    badValue T ≤ badValue U + 1 := by
  classical
  have hh := sum_diff_single
    (fun r : Fin N => if 0 ∈ T r then (0 : ℝ) else 1)
    (fun r : Fin N => if 0 ∈ U r then (0 : ℝ) else 1) e.lower (by
      intro r hr; rw [e.unchanged r hr])
  have hleft : (if 0 ∈ T e.lower then (0 : ℝ) else 1) ≤ 1 := by
    split_ifs <;> norm_num
  have hright : 0 ≤ (if 0 ∈ U e.lower then (0 : ℝ) else 1) := by
    split_ifs <;> norm_num
  change (∑ r : Fin N, if 0 ∈ T r then (0 : ℝ) else 1) ≤
    (∑ r : Fin N, if 0 ∈ U r then (0 : ℝ) else 1) + 1
  linarith

theorem rank_bad_eq {N : ℕ} {T U : Hierarchy N} (e : RankEdge T U) :
    badValue T = badValue U := by
  classical
  unfold badValue
  simp_rw [e.swapped]
  exact (Equiv.sum_comp (Equiv.swap e.lower e.upper)
    (fun r => if 0 ∈ T r then (0 : ℝ) else 1)).symm

theorem cherryValue_at {N : ℕ} {T : Hierarchy N} (hT : Valid T)
    (r : Fin N) (hr : T r = cherry) : cherryValue T = (r.val : ℝ) + 1 := by
  classical
  unfold cherryValue
  rw [Finset.sum_eq_single r]
  · simp [hr]
  · intro s hs hsr
    have hne : T s ≠ cherry := by
      intro he
      exact hsr (hT.injective (he.trans hr.symm))
    simp [hne]
  · simp

theorem nni_cherry_eq {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U)
    (hT : Contains cherry T) (hU : Contains cherry U) :
    cherryValue T = cherryValue U := by
  classical
  rcases hT with ⟨r, hr⟩
  have hri : r ≠ e.lower := by
    intro he
    subst r
    rcases hU with ⟨s, hs⟩
    by_cases hsi : s = e.lower
    · subst s
      exact e.changed (hr.trans hs.symm)
    · have hTs : T s = cherry := (e.unchanged s hsi).symm.trans hs
      exact hsi (e.valid_left.injective (hTs.trans hr.symm))
  have hUr : U r = cherry := (e.unchanged r hri).trans hr
  rw [cherryValue_at e.valid_left r hr, cherryValue_at e.valid_right r hUr]

theorem rank_cherry_bound {N : ℕ} {T U : Hierarchy N} (e : RankEdge T U)
    (hT : Contains cherry T) : cherryValue T ≤ cherryValue U + 1 := by
  classical
  rcases hT with ⟨r, hr⟩
  let s : Fin N := Equiv.swap e.lower e.upper r
  have hs : U s = cherry := by
    rw [e.swapped]
    simpa [s, Equiv.swap_apply_self] using hr
  rw [cherryValue_at e.valid_left r hr, cherryValue_at e.valid_right s hs]
  have hindex : r.val ≤ s.val + 1 := by
    by_cases ha : r = e.lower
    · subst r
      simp only [s, Equiv.swap_apply_left]
      have hc := e.consecutive
      omega
    · by_cases hb : r = e.upper
      · subst r
        simp only [s, Equiv.swap_apply_right]
        exact Nat.le_of_eq e.consecutive.symm
      · simp only [s, Equiv.swap_apply_of_ne_of_ne ha hb]
        omega
  have hcast : (r.val : ℝ) ≤ (s.val : ℝ) + 1 := by exact_mod_cast hindex
  linarith

theorem Walk.allowed_left {N : ℕ} {allow : Hierarchy N → Prop}
    {T U : Hierarchy N} {a b : ℕ} (p : Walk allow T U a b) : allow T := by
  cases p with
  | nil hv ha => exact ha
  | nni ha e q => exact ha
  | rank ha e q => exact ha

theorem walk_potentials {N : ℕ} {T U : Hierarchy N} {a b : ℕ}
    (p : Walk (Contains cherry) T U a b) :
    badValue T ≤ badValue U + (a : ℝ) ∧
    cherryValue T ≤ cherryValue U + (b : ℝ) := by
  induction p with
  | nil hv ha => simp
  | @nni T V U a b ha e q ih =>
    have hb := nni_bad_bound e
    have hc := nni_cherry_eq e ha q.allowed_left
    constructor
    · push_cast; linarith [ih.1]
    · linarith [ih.2]
  | @rank T V U a b ha e q ih =>
    have hb := rank_bad_eq e
    have hc := rank_cherry_bound e ha
    constructor
    · linarith [ih.1]
    · push_cast; linarith [ih.2]

private theorem sum_lt_index (N j : ℕ) (hj : j < N) :
    (∑ r : Fin N, if r.val < j then (1 : ℝ) else 0) = (j : ℝ) := by
  classical
  let a : Fin N := ⟨j, hj⟩
  have hset : (Finset.univ.filter (fun r : Fin N => r.val < j)) = Finset.Iio a := by
    ext r
    simp [a, Fin.lt_def]
  calc
    (∑ r : Fin N, if r.val < j then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j), (1 : ℝ) := by
          rw [Finset.sum_filter]
    _ = ((Finset.univ.filter (fun r : Fin N => r.val < j)).card : ℝ) := by simp
    _ = (j : ℝ) := by rw [hset, Fin.card_Iio]

theorem badValue_P (k j : ℕ) (hj : j ≤ k) : badValue (P k j) = (j : ℝ) := by
  classical
  unfold badValue
  calc
    (∑ r : Fin (k + 2), if 0 ∈ P k j r then (0 : ℝ) else 1) =
        ∑ r : Fin (k + 2), if r.val < j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : r.val < j
      · have hn : 0 ∉ P k j r := by
          change ¬pRaw j (r.val + 1) 0
          simp only [pRaw]
          omega
        simp [h, hn]
      · have hm : 0 ∈ P k j r := by
          change pRaw j (r.val + 1) 0
          simp only [pRaw]
          omega
        simp [h, hm]
    _ = (j : ℝ) := sum_lt_index (k + 2) j (by omega)

theorem cherryValue_P (k j : ℕ) (hj : j ≤ k) :
    cherryValue (P k j) = (j : ℝ) + 1 := by
  let r : Fin (k + 2) := ⟨j, by omega⟩
  have hr : P k j r = cherry := by
    ext x
    change pRaw j (j + 1) x ↔ x ≤ 1
    unfold pRaw
    omega
  exact cherryValue_at (valid_P k j hj) r hr

theorem preserving_counts (k a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) : k ≤ a ∧ k ≤ b := by
  have hp := walk_potentials p
  change badValue (P k k) ≤ badValue (P k 0) + (a : ℝ) ∧
    cherryValue (P k k) ≤ cherryValue (P k 0) + (b : ℝ) at hp
  rw [badValue_P k k le_rfl, badValue_P k 0 (by omega),
    cherryValue_P k k le_rfl, cherryValue_P k 0 (by omega)] at hp
  norm_num at hp
  constructor
  · exact hp.1
  · exact_mod_cast (by linarith [hp.2] : (k : ℝ) ≤ (b : ℝ))

theorem preserving_lower (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ + 1) ≤ cost ρ a b := by
  rcases preserving_counts k a b p with ⟨ha, hb⟩
  have ha' : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  dsimp [cost]
  nlinarith

theorem preserving_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk (Contains cherry) (source k) (target k) a b ∧
      w = cost ρ a b} ((k : ℝ) * (ρ + 1)) := by
  constructor
  · refine ⟨k, k, preserving_walk k, ?_⟩
    dsimp [cost]
    ring
  · rintro w ⟨a, b, p, rfl⟩
    exact preserving_lower k ρ hρ a b p

end WeightedCluster
