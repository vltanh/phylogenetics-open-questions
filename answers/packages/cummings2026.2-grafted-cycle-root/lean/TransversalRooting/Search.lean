module

public import TransversalRooting.Defs

@[expose] public section

namespace TransversalRooting


/-- Consecutive cut indices bound the projected gap, including the ends. -/
theorem balanced_panel_gap (length j : ℕ) (h : 1 < length)
    (_hj : j < min 5 length) :
    balancedCut length (j+1) - balancedCut length j ≤ (length+4)/5 := by
  unfold balancedCut
  by_cases h' : length ≤ 5
  · rw [min_eq_right h', Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)]
    omega
  rw [min_eq_left (by omega), Nat.add_mul, Nat.one_mul]
  omega

/-- A balanced subdivision of the current half-open interval fits in a legal panel. -/
theorem panel_exists {m a b : ℕ} (hm : 5 ≤ m) (hb : b ≤ m) (h : 1 < b-a) :
    ∃ P : Finset ℕ, 0 ∈ P ∧ P ⊆ Finset.range m ∧ P.card = 5 ∧
      ∀ j, 0 < j → j < min 5 (b-a) → a + balancedCut (b-a) j ∈ P := by
  let f := fun j => a + balancedCut (b-a) (j+1)
  let s := insert 0 ((Finset.range (min 5 (b-a) - 1)).image f)
  have hs : s ⊆ Finset.range m := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hx with rfl | hi
    · omega
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj
    have lt : balancedCut (b-a) (j+1) < b-a := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < min 5 (b-a))).mpr
      rw [Nat.mul_comm (b-a)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    change a + balancedCut (b-a) (j+1) < m
    omega
  have hc : s.card ≤ 5 := by
    apply (Finset.card_insert_le _ _).trans
    have hcard := Finset.card_image_le (f := f) (s := Finset.range (min 5 (b-a) - 1))
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨P, hP, hp, hq⟩ := Finset.exists_subsuperset_card_eq hs hc (by simpa)
  refine ⟨P, hP (Finset.mem_insert_self _ _), hp, hq, ?_⟩
  intro j hj hk
  apply hP
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨j-1, Finset.mem_range.mpr (by omega), by
    simp only [f, Nat.sub_add_cancel hj]⟩

/-- Any interval inside one observed gap avoids all internal cuts and contracts. -/
theorem observed_gap (a b lo hi : ℕ) (ha : a ≤ lo) (hc : lo < hi) (hb : hi ≤ b)
    (h : 1 < b-a) (P : Finset ℕ)
    (hp : ∀ j, 0 < j → j < min 5 (b-a) → a + balancedCut (b-a) j ∈ P)
    (hn : ∀ v ∈ P, ¬ (lo < v ∧ v < hi)) :
    hi - lo ≤ (b-a+4)/5 := by
  let N := min 5 (b-a)
  have hN : 0 < N := by unfold N; omega
  have he : balancedCut (b-a) N = b-a := Nat.mul_div_cancel_left _ hN
  let J := (Finset.range (N+1)).filter fun j => a + balancedCut (b-a) j ≤ lo
  have hJ : J.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa [balancedCut]
  let j := J.max' hJ
  obtain ⟨hr, hl⟩ := Finset.mem_filter.mp (J.max'_mem hJ)
  change a + balancedCut (b-a) j ≤ lo at hl
  have hr' : j < N+1 := Finset.mem_range.mp hr
  have hj : j < N := by
    have hne : j ≠ N := fun h' => by rw [h', he] at hl; omega
    omega
  have hnext : lo < a + balancedCut (b-a) (j+1) := by
    by_contra! h'
    have hj' : j+1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h'⟩
    have : j+1 ≤ j := Finset.le_max' J (j+1) hj'
    omega
  have htop : hi ≤ a + balancedCut (b-a) (j+1) := by
    rcases Nat.eq_or_lt_of_le hj with e | l
    · rw [show j+1=N from e, he]
      omega
    have := hn _ (hp (j+1) (by omega) l)
    omega
  have := balanced_panel_gap (b-a) j h hj
  omega

/-- A ceiling division at each step is equivalent to a single rounded power bound. -/
theorem rounded_search (m q r : ℕ) (hr : 0 < r) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ m)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+r-1)/r) :
    sizes q ≤ (m+r^q-1)/r^q := by
  have hh (i t : ℕ) (h : m ≤ r^i * t) : sizes i ≤ t := by
    induction i generalizing t with
    | zero => simpa using hstart.trans h
    | succ i ih =>
      rw [pow_succ, Nat.mul_assoc] at h
      have h' := ih (r*t) h
      apply (hstep i).trans
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      rw [Nat.succ_mul, Nat.mul_comm t r]
      omega
  apply hh
  have hpow : 0 < r^q := by positivity
  have hd := Nat.div_add_mod (m+r^q-1) (r^q)
  have hmod := Nat.mod_lt (m+r^q-1) hpow
  omega

/-- Conditional number of surviving cycle edges after adaptive panels. -/
theorem adaptive_interval_bound (m q : ℕ) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ m)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+4)/5) :
    sizes q ≤ (m+5^q-1)/5^q := by
  apply rounded_search m q 5 (by decide) sizes hstart
  intro j
  have := hstep j
  omega

/-- Conditional number of surviving piece edges after centroid comparisons. -/
theorem centroid_bound (e q : ℕ) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ e)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+1)/2) :
    sizes q ≤ (e+2^q-1)/2^q := by
  apply rounded_search e q 2 (by decide) sizes hstart
  intro j
  have := hstep j
  omega

end TransversalRooting
