import KernelCalibration.Fourier

namespace KernelCalibration
open scoped BigOperators

theorem embed_at {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1))
    (a : Word k) (j : Fin k) :
    embed h i a ⟨i.val + j.val, by omega⟩ = a j := by
  simp [embed]

theorem embed_zero {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) :
    embed h i (zeroWord k) = zeroWord L := by
  funext j
  simp [embed, zeroWord]

theorem embed_injective {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) :
    Function.Injective (embed h i) := by
  intro a b hab
  funext j
  have := congrFun hab ⟨i.val + j.val, by omega⟩
  simpa only [embed_at] using this

theorem embed_character {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1))
    (a : Word k) (x : Word L) :
    character (embed h i a) x = character a (window h i x) := by
  classical
  let e : Fin k ↪ Fin L := ⟨fun j => ⟨i.val + j.val, by omega⟩,
    by intro u v huv; apply Fin.ext; exact Nat.add_left_cancel (show i.val + u.val = i.val + v.val from congrArg Fin.val huv)⟩
  let s : Finset (Fin L) := Finset.univ.map e
  have outside (j : Fin L) (hj : j ∉ s) : embed h i a j = 0 := by
    unfold embed
    split_ifs with hr
    · exfalso
      apply hj
      apply Finset.mem_map.mpr
      exact ⟨⟨j.val - i.val, by omega⟩, Finset.mem_univ _, by
        apply Fin.ext
        change i.val + (j.val - i.val) = j.val
        omega⟩
    · rfl
  calc
    character (embed h i a) x = ∏ j ∈ s, baseSign (embed h i a j) (x j) := by
      unfold character
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro j _ hj
      simp [outside j hj]
    _ = character a (window h i x) := by
      rw [show s = Finset.univ.map e from rfl, Finset.prod_map]
      unfold character
      apply Finset.prod_congr rfl
      intro j _
      exact congrArg (fun z => baseSign z (x (e j))) (embed_at h i a j)

theorem embed_degree {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1))
    (a : Word k) : degree (embed h i a) = degree a := by
  classical
  let e : Fin k ↪ Fin L := ⟨fun j => ⟨i.val + j.val, by omega⟩,
    by intro u v huv; apply Fin.ext; exact Nat.add_left_cancel (show i.val + u.val = i.val + v.val from congrArg Fin.val huv)⟩
  have hs : (Finset.univ.filter fun j => embed h i a j ≠ 0) =
      (Finset.univ.filter fun j => a j ≠ 0).map e := by
    ext j
    constructor
    · intro hj
      have hn := (Finset.mem_filter.mp hj).2
      have hr : i.val ≤ j.val ∧ j.val < i.val + k := by
        by_contra hc
        simp [embed, hc] at hn
      apply Finset.mem_map.mpr
      refine ⟨⟨j.val - i.val, by omega⟩, ?_, ?_⟩
      · simpa [embed, hr] using hn
      · apply Fin.ext
        change i.val + (j.val - i.val) = j.val
        omega
    · intro hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj
      change (⟨i.val + u.val, by omega⟩ : Fin L) ∈ _
      simpa [embed_at] using hu
  unfold degree
  rw [hs, Finset.card_map]

theorem shifted_patterns_distinct {L k : ℕ} (h : k ≤ L) (a : Word k)
    (ha : a ≠ zeroWord k) :
    Function.Injective (fun i : Fin (L - k + 1) => embed h i a) := by
  classical
  let s := Finset.univ.filter fun j : Fin k => a j ≠ 0
  have hs : s.Nonempty := by
    by_contra he
    apply ha
    funext j
    have hh : j ∉ s := by simpa [Finset.not_nonempty_iff_eq_empty.mp he]
    simpa [s, zeroWord] using hh
  let t := s.min' hs
  have ht : a t ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have earlier (u : Fin k) (hu : u < t) : a u = 0 := by
    by_contra hne
    have hm := Finset.min'_le s u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact (not_le_of_gt hu) hm
  have one_direction (i j : Fin (L - k + 1)) (hij : i.val < j.val) :
      embed h i a ≠ embed h j a := by
    intro heq
    let p : Fin L := ⟨i.val + t.val, by omega⟩
    have left : embed h i a p = a t := by simpa [p] using embed_at h i a t
    have right : embed h j a p = 0 := by
      unfold embed
      split_ifs with hr
      · apply earlier
        change p.val - j.val < t.val
        change i.val + t.val - j.val < t.val
        have hp : j.val ≤ i.val + t.val := hr.1
        omega
      · rfl
    have := congrFun heq p
    rw [left, right] at this
    exact ht this
  intro i j hij
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact one_direction i j hlt hij
  · exact one_direction j i hgt hij.symm

theorem profile_expansion {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (x : Word L) (z : Fin d) :
    profile h φ x z = ∑ i : Fin (L - k + 1), ∑ a : Word k,
      coefficient (fun w => φ w z) a * character (embed h i a) x := by
  simp only [embed_character, fourier_inversion, profile]

theorem profile_coefficient {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (z : Fin d) (b : Word L) :
    coefficient (fun x => profile h φ x z) b =
      pooled h (coefficient (fun w => φ w z)) b := by
  have hf : (fun x => profile h φ x z) = fun x =>
      ∑ i : Fin (L - k + 1), ∑ a : Word k,
        coefficient (fun w => φ w z) a * character (embed h i a) x := by
    funext x
    exact profile_expansion h φ x z
  rw [hf]
  simp only [coefficient_sum, coefficient_mul, coefficient_character, pooled]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

theorem profile_no_high_degree {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (z : Fin d) (b : Word L) (hb : k < degree b) :
    coefficient (fun x => profile h φ x z) b = 0 := by
  rw [profile_coefficient]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  have hne : embed h i a ≠ b := by
    intro he
    have := degree_le a
    rw [← embed_degree h i a, he] at this
    omega
  simp [hne]

theorem profile_moment_formula {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (ρ : ℝ) :
    expectedDistance ρ (profile h φ) =
      2 * ∑ b : Word L,
        (∑ z : Fin d, (pooled h (coefficient (fun w => φ w z)) b)^2) *
          (1 - ρ ^ degree b) := by
  rw [expected_distance_formula]
  simp only [energy, profile_coefficient]

theorem character_difference_covariance {n : ℕ} (ρ : ℝ) (a b : Word n) :
    average (fun x => ∑ y : Word n, wordTransition ρ x y *
      ((character a x - character a y) * (character b x - character b y))) =
      if a = b then 2 * (1 - ρ ^ degree a) else 0 := by
  have c (u v : Word n) :
      average (fun x => character u x * noise ρ (character v) x) =
        if u = v then ρ ^ degree u else 0 := by
    simp_rw [noise_character]
    have he : (fun x => character u x * (ρ ^ degree v * character v x)) =
        fun x => ρ ^ degree v * (character u x * character v x) := by funext x; ring
    rw [he, average_mul]
    change ρ ^ degree v * coefficient (character u) v = _
    rw [coefficient_character]
    split_ifs with huv
    · subst v; ring
    · ring
  have p (u v : Word n) : average (fun x => character u x * character v x) =
      if u = v then 1 else 0 := coefficient_character u v
  have expand :
      average (fun x => ∑ y : Word n, wordTransition ρ x y *
        ((character a x - character a y) * (character b x - character b y))) =
        2 * average (fun x => character a x * character b x) -
        average (fun x => character a x * noise ρ (character b) x) -
        average (fun x => character b x * noise ρ (character a) x) := by
    have point (x : Word n) : (∑ y : Word n, wordTransition ρ x y *
        ((character a x - character a y) * (character b x - character b y))) =
        character a x * character b x - character a x * noise ρ (character b) x -
          character b x * noise ρ (character a) x +
            noise ρ (fun z => character a z * character b z) x := by
      calc
        _ = ∑ y, (character a x * character b x * wordTransition ρ x y -
            character a x * (wordTransition ρ x y * character b y) -
            character b x * (wordTransition ρ x y * character a y) +
            wordTransition ρ x y * (character a y * character b y)) := by
              apply Finset.sum_congr rfl
              intro y _
              ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, word_transition_sum, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
    have hav := average_noise ρ (fun z : Word n => character a z * character b z)
    unfold average at hav
    simp only [average, point, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      add_div, sub_div, hav]
    ring
  rw [expand, p, c, c]
  by_cases hab : a = b
  · subst b; simp; ring
  · simp [hab, Ne.symm hab]

theorem shifted_character_moment {L k : ℕ} (h : k ≤ L) (a : Word k) (ρ : ℝ) :
    scalarMoment ρ (fun x : Word L => ∑ i : Fin (L - k + 1),
      character a (window h i x)) =
        2 * (L - k + 1 : ℕ) * (1 - ρ ^ degree a) := by
  by_cases ha : a = zeroWord k
  · subst a
    simp [scalarMoment, degree, zeroWord, character_zero, average]
  · have inj := shifted_patterns_distinct h a ha
    have expand :
        scalarMoment ρ (fun x : Word L => ∑ i : Fin (L - k + 1),
          character a (window h i x)) =
        ∑ i : Fin (L - k + 1), ∑ j : Fin (L - k + 1),
          average (fun x => ∑ y : Word L, wordTransition ρ x y *
            ((character (embed h i a) x - character (embed h i a) y) *
             (character (embed h j a) x - character (embed h j a) y))) := by
      unfold scalarMoment
      simp_rw [← embed_character, ← Finset.sum_sub_distrib, pow_two,
        Finset.sum_mul, Finset.mul_sum]
      have exch (f : Word L → Fin (L-k+1) → Fin (L-k+1) → ℝ) :
          (∑ y, ∑ i, ∑ j, f y i j) = ∑ i, ∑ j, ∑ y, f y i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      simp only [exch, average_sum]
    rw [expand]
    simp_rw [character_difference_covariance, inj.eq_iff, embed_degree]
    simp
    ring

end KernelCalibration
