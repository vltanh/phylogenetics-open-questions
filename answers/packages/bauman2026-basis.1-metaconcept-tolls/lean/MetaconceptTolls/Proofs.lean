import MetaconceptTolls.Model

namespace MetaconceptTolls

private theorem size_pos (T : Tree) : 1 ≤ size T := by
  induction T with
  | leaf => simp [size]
  | node l r hl hr => simp only [size]; omega

private theorem size_comb {n : ℕ} (hn : 1 ≤ n) : size (comb n) = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz, comb, size]
    · simp [comb, hz, size, ih (by omega), Nat.add_comm]

private theorem size_pad (T : Tree) (m : ℕ) : size (pad T m) = size T + m := by
  induction m with
  | zero => simp [pad]
  | succ m ih => simp only [pad, size, ih]; omega

private theorem score_node_ordered (toll : ℕ → ℕ → ℝ) (l r : Tree)
    (ordered : size l ≤ size r) :
    daughterScore toll (.node l r) =
      toll (size l) (size r) + daughterScore toll l + daughterScore toll r := by
  simp [daughterScore, min_eq_left ordered, max_eq_right ordered]

theorem telescope_size_potential (h : ℕ → ℝ) (zeroLeaf : h 1 = 0) (T : Tree) :
    daughterScore (sizePotential h) T = h (size T) := by
  induction T with
  | leaf => simp [daughterScore, size, zeroLeaf]
  | node l r hl hr =>
    simp only [daughterScore, sizePotential, size, hl, hr, min_add_max]
    rcases le_total (size l) (size r) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      ring
    · rw [min_eq_right hle, max_eq_left hle]
      ring

private theorem scores_agree_on_size {n : ℕ} {f g : ℕ → ℕ → ℝ}
    (agree : ∀ a b, 1 ≤ a → a ≤ b → a + b ≤ n → f a b = g a b)
    (T : Tree) (fits : size T ≤ n) : daughterScore f T = daughterScore g T := by
  induction T with
  | leaf => rfl
  | node l r hl hr =>
    have childSizes : size l + size r ≤ n := fits
    have lo : 1 ≤ min (size l) (size r) := le_min (size_pos l) (size_pos r)
    have hi : min (size l) (size r) ≤ max (size l) (size r) :=
      (min_le_left ..).trans (le_max_left ..)
    have sum_le : min (size l) (size r) + max (size l) (size r) ≤ n := by
      simpa only [min_add_max] using childSizes
    simp only [daughterScore, agree _ _ lo hi sum_le, hl (by omega), hr (by omega)]

private theorem score_padding_difference (toll : ℕ → ℕ → ℝ) (T U : Tree)
    (same : size T = size U) (m : ℕ) :
    daughterScore toll (pad T m) - daughterScore toll (pad U m) =
      daughterScore toll T - daughterScore toll U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have samePad : size (pad T m) = size (pad U m) := by simp [size_pad, same]
      simp only [pad, score_node_ordered toll .leaf _ (size_pos (pad T m)),
        score_node_ordered toll .leaf _ (size_pos (pad U m)), samePad]
      linarith

theorem fixed_size_kernel (n : ℕ) (positive : 1 ≤ n) (toll : ℕ → ℕ → ℝ) :
    (∀ T, size T = n → daughterScore toll T = daughterScore toll (comb n)) ↔
    ∃ h : ℕ → ℝ, h 1 = 0 ∧
      ∀ a b, 1 ≤ a → a ≤ b → a+b ≤ n → toll a b = sizePotential h a b := by
  constructor
  · intro constant
    let h : ℕ → ℝ := fun s => daughterScore toll (comb s)
    have model (T : Tree) (fits : size T ≤ n) : daughterScore toll T = h (size T) := by
      have eqSize := size_comb (size_pos T)
      have paddedT : size (pad T (n - size T)) = n := by rw [size_pad]; omega
      have paddedComb : size (pad (comb (size T)) (n - size T)) = n := by
        rw [size_pad, eqSize]; omega
      have difference := score_padding_difference toll T _ eqSize.symm (n - size T)
      rw [constant _ paddedT, constant _ paddedComb, sub_self] at difference
      exact sub_eq_zero.mp difference.symm
    refine ⟨h, by simp [h, comb, daughterScore], ?_⟩
    intro a b ha hab fits
    have hb : 1 ≤ b := ha.trans hab
    have forkSize : size (.node (comb a) (comb b)) = a+b := by
      simp [size, size_comb ha, size_comb hb]
    have fork := model (.node (comb a) (comb b)) (by omega)
    rw [score_node_ordered toll _ _ (by simpa only [size_comb ha, size_comb hb]),
      size_comb ha, size_comb hb, forkSize] at fork
    change toll a b + h a + h b = h (a+b) at fork
    unfold sizePotential
    linarith
  · rintro ⟨h, hleaf, agree⟩ T hT
    have hc := size_comb positive
    rw [scores_agree_on_size agree T hT.le, scores_agree_on_size agree (comb n) hc.le,
      telescope_size_potential h hleaf, telescope_size_potential h hleaf, hT, hc]

private theorem daughterCounts_comb (u v n : ℕ) (observed : 2 ≤ u) :
    daughterCounts (u,v) (comb n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn, comb, daughterCounts]
    · have hpos := size_pos (comb n)
      have diff : (1, size (comb n)) ≠ (u,v) := by
        intro same
        have : 1 = u := congrArg Prod.fst same
        omega
      simp [comb, hn, daughterCounts, size, min_eq_left hpos, max_eq_right hpos, diff, ih]

private theorem daughterCounts_pad (u v : ℕ) (observed : 2 ≤ u) (T : Tree) (m : ℕ) :
    daughterCounts (u,v) (pad T m) = daughterCounts (u,v) T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpos := size_pos (pad T m)
    have diff : (1, size (pad T m)) ≠ (u,v) := by
      intro same
      have : 1 = u := congrArg Prod.fst same
      omega
    simp [pad, daughterCounts, size, min_eq_left hpos, max_eq_right hpos, diff, ih]

theorem padded_fork_unit_contrast (n a b u v : ℕ)
    (left : 2 ≤ a) (ordered : a ≤ b) (_fits : a+b ≤ n)
    (observed : 2 ≤ u) (_orderedObserved : u ≤ v) :
    daughterCounts (u,v) (pad (Tree.node (comb a) (comb b)) (n-(a+b))) =
      if (u,v) = (a,b) then 1 else 0 := by
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := ha.trans ordered
  rw [daughterCounts_pad _ _ observed]
  simp only [daughterCounts, size_comb ha, size_comb hb, min_eq_left ordered,
    max_eq_right ordered, daughterCounts_comb _ _ _ observed, add_zero]
  by_cases same : (a,b) = (u,v)
  · simp [same]
  · simp [same, Ne.symm same]

private theorem normalized_square (a b : ℕ) :
    (↑(max a b - min a b) : ℝ)^2 = ((a : ℝ) - (b : ℝ))^2 := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, Nat.cast_sub hab]
    ring
  · rw [max_eq_left hba, min_eq_right hba, Nat.cast_sub hba]

theorem quadratic_colless_clade_formula (T : Tree) :
    balanceScore (fun d => (d : ℝ)^2) T =
      cladeScore (fun s => (s : ℝ)^2) T - 2 * (size T : ℝ)^2 + 2 * (size T : ℝ) := by
  induction T with
  | leaf => norm_num [balanceScore, cladeScore, daughterScore, size]
  | node l r hl hr =>
    unfold balanceScore cladeScore at *
    simp only [daughterScore, size, normalized_square, min_add_max, Nat.cast_add, hl, hr]
    ring

private theorem paritySign_twice (a : ℕ) : paritySign (a + a) = 1 := by
  have step : a + a = 2 * a := by omega
  simp [paritySign, step, pow_mul]

private theorem paritySign_sub (a b : ℕ) (ordered : a ≤ b) :
    paritySign (b - a) = paritySign (a + b) := by
  have align : a + b = (b - a) + (a + a) := by omega
  rw [align]
  change paritySign (b-a) = (-1 : ℝ)^((b-a)+(a+a))
  rw [pow_add]
  change paritySign (b-a) = paritySign (b-a) * paritySign (a+a)
  rw [paritySign_twice, mul_one]

private theorem paritySign_mod_two (d : ℕ) : paritySign d = paritySign (d % 2) := by
  have hd : d = d % 2 + (d / 2 + d / 2) := by omega
  conv_lhs => rw [hd]
  change (-1 : ℝ)^(d%2+(d/2+d/2)) = paritySign (d%2)
  rw [pow_add]
  change paritySign (d%2) * paritySign (d/2+d/2) = paritySign (d%2)
  rw [paritySign_twice, mul_one]

private theorem apply_toll_at_fork (g k : ℕ → ℝ)
    (agree : ∀ T, balanceScore g T = cladeScore k T)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : g (b - a) = k (a + b) := by
  have hb := ha.trans hab
  have fork := agree (.node (comb a) (comb b))
  have left := agree (comb a)
  have right := agree (comb b)
  unfold balanceScore cladeScore at fork left right
  rw [score_node_ordered _ _ _ (by simpa only [size_comb ha, size_comb hb]),
    score_node_ordered _ _ _ (by simpa only [size_comb ha, size_comb hb]),
    size_comb ha, size_comb hb, left, right] at fork
  linarith

theorem universal_clade_toll_without_size_correction (g : ℕ → ℝ) :
    (∃ k, ∀ T, balanceScore g T = cladeScore k T) ↔
      ∃ B C : ℝ, ∀ d, g d = B * paritySign d + C := by
  constructor
  · rintro ⟨k, agree⟩
    refine ⟨(g 0 - g 1) / 2, (g 0 + g 1) / 2, fun d => ?_⟩
    have atLeaves := apply_toll_at_fork g k agree 1 (d+1) (by omega) (by omega)
    have atMiddle := apply_toll_at_fork g k agree (d/2 + 1) (d/2 + 1 + d%2)
      (by omega) (by omega)
    have equal : g d = g (d % 2) := by
      have left : d+1-1 = d := by omega
      have right : d/2+1+d%2-(d/2+1) = d%2 := by omega
      have sum_eq : d/2+1+(d/2+1+d%2) = 1+(d+1) := by omega
      rw [left] at atLeaves
      rw [right, sum_eq] at atMiddle
      exact atLeaves.trans atMiddle.symm
    rw [equal, paritySign_mod_two]
    have cases : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases cases with hz | hz <;> rw [hz] <;> norm_num [paritySign] <;> ring
  · rintro ⟨B, C, formula⟩
    refine ⟨fun s => B * paritySign s + C, fun T => ?_⟩
    apply scores_agree_on_size (n := size T) _ T le_rfl
    intro a b _ ordered _
    rw [formula, paritySign_sub a b ordered]

private theorem score_sub (f k : ℕ → ℕ → ℝ) (T : Tree) :
    daughterScore (fun a b => f a b - k a b) T =
      daughterScore f T - daughterScore k T := by
  induction T with
  | leaf => simp [daughterScore]
  | node l r hl hr => simp only [daughterScore, hl, hr]; ring

private theorem fixed_split_relation {n : ℕ} (hn : 1 ≤ n) {g : ℕ → ℝ}
    (rep : cladeRepresentable n g) :
    ∃ F h : ℕ → ℝ, ∀ a b, 1 ≤ a → a ≤ b → a+b ≤ n →
      g (b-a) = F (a+b) - h a - h b := by
  obtain ⟨k, hrep⟩ := rep
  let t := fun a b => g (b-a) - k (a+b)
  have score (T : Tree) (hT : size T = n) : daughterScore t T = 0 := by
    change daughterScore (fun a b => g (b-a) - k (a+b)) T = 0
    rw [score_sub]
    exact sub_eq_zero.mpr (hrep T hT)
  obtain ⟨h, _, equal⟩ := (fixed_size_kernel n hn t).mp
    (fun T hT => (score T hT).trans (score (comb n) (size_comb hn)).symm)
  refine ⟨fun s => k s + h s, h, ?_⟩
  intro a b ha hab hsize
  have hp := equal a b ha hab hsize
  change g (b-a) - k (a+b) = sizePotential h a b at hp
  unfold sizePotential at hp
  linarith

private def secondDifference (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  g (d+1) + g (if d = 0 then 1 else d-1) - 2 * g d

private theorem mixed_fork_difference {n : ℕ} {g F h : ℕ → ℝ}
    (eqs : ∀ a b, 1 ≤ a → a ≤ b → a+b ≤ n →
      g (b-a) = F (a+b) - h a - h b)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (fits : a+b+2 ≤ n) :
    secondDifference g (b-a) = 2*F (a+b+1) - F (a+b) - F (a+b+2) := by
  have first := eqs a b ha hab (by omega)
  have second := eqs a (b+1) ha (by omega) (by omega)
  have last := eqs (a+1) (b+1) (by omega) (by omega) (by omega)
  have third : g (if b-a = 0 then 1 else b-a-1) =
      F (a+b+1) - h (a+1) - h b := by
    by_cases diagonal : b = a
    · subst b
      have same := eqs a (a+1) ha (by omega) (by omega)
      rw [show a+1-a=1 by omega, show a+(a+1)=a+a+1 by omega] at same
      simp only [Nat.sub_self, ite_true]
      linarith
    · have cross := eqs (a+1) b (by omega) (by omega) (by omega)
      rw [show b-(a+1)=b-a-1 by omega, show a+1+b=a+b+1 by omega] at cross
      simpa only [ite_eq_right (show b-a ≠ 0 by omega)] using cross
  rw [show b+1-a=b-a+1 by omega, show a+(b+1)=a+b+1 by omega] at second
  rw [show b+1-(a+1)=b-a by omega, show a+1+(b+1)=a+b+2 by omega] at last
  unfold secondDifference
  linarith

private theorem mixed_step {n : ℕ} {g : ℕ → ℝ} (hn : 1 ≤ n)
    (rep : cladeRepresentable n g) (d : ℕ) (hd : 2 ≤ d) (fits : d+4 ≤ n) :
    secondDifference g d = secondDifference g (d-2) := by
  obtain ⟨F, h, eqs⟩ := fixed_split_relation hn rep
  have first := mixed_fork_difference eqs (a := 1) (b := d+1)
    (by omega) (by omega) (by omega)
  have second := mixed_fork_difference eqs (a := 2) (b := d)
    (by omega) (by omega) (by omega)
  rw [show d+1-1=d by omega, show 1+(d+1)=2+d by omega] at first
  exact first.trans second.symm

private theorem polynomial_with_tail {n : ℕ} (hn : 3 ≤ n)
    {g : ℕ → ℝ} (A B C E : ℝ)
    (formula : ∀ d ≤ n-2, g d = polynomial A B C d + if d = n-2 then E else 0) :
    cladeRepresentable n g := by
  let q := fun s : ℕ => A * (-2 * (s : ℝ)^2 + 2*s)
  let k := fun s => polynomial A B C s + (if s = n-1 then E else 0) +
    (if s = n then q n else 0)
  let h := fun s => q s - (if s = n-1 then E else 0) - (if s = n then q n else 0)
  have qone : q 1 = 0 := by simp [q]
  have hleaf : h 1 = 0 := by
    simp [h, qone, show 1 ≠ n-1 by omega, show 1 ≠ n by omega]
  have hroot : h n = 0 := by simp [h, show n ≠ n-1 by omega]
  refine ⟨k, fun T hT => ?_⟩
  have align (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (fits : a+b ≤ n) :
      g (b-a) - k (a+b) = sizePotential h a b := by
    have eiff : b-a = n-2 ↔ b = n-1 := by omega
    rw [formula _ (by omega), if_congr eiff rfl rfl]
    unfold k sizePotential h polynomial
    rw [paritySign_sub a b hab, Nat.cast_sub hab, Nat.cast_add]
    simp only [show a ≠ n-1 by omega, show a ≠ n by omega, show b ≠ n by omega, ite_false]
    simp only [q, Nat.cast_add]
    ring
  have score := scores_agree_on_size align T hT.le
  rw [score_sub, telescope_size_potential h hleaf, hT, hroot] at score
  exact sub_eq_zero.mp score

private theorem polynomial_representable {n : ℕ} (hn : 3 ≤ n) (A B C : ℝ) :
    cladeRepresentable n (polynomial A B C) := by
  apply polynomial_with_tail hn A B C 0
  intro d _
  simp

private theorem interior_coefficients (n : ℕ) (hn : 5 ≤ n) (g : ℕ → ℝ)
    (rep : cladeRepresentable n g) :
    ∃ A B C : ℝ, ∀ d ≤ n-3, g d = polynomial A B C d := by
  let A := (g 2 - g 0)/4
  let B := (A + g 0 - g 1)/2
  let C := g 0 - B
  let p := polynomial A B C
  have base0 : g 0 = p 0 := by simp [p, polynomial, paritySign, C]
  have base1 : g 1 = p 1 := by simp [p, polynomial, paritySign, C, B]; ring
  have base2 : g 2 = p 2 := by norm_num [p, polynomial, paritySign, C, A]
  have repP := polynomial_representable (n := n) (by omega) A B C
  refine ⟨A, B, C, fun d => ?_⟩
  change d ≤ n-3 → g d = p d
  induction d using Nat.strong_induction_on with
  | ind d smaller =>
    intro hd
    by_cases tiny : d ≤ 2
    · have cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · exact base0
      · exact base1
      · exact base2
    · obtain ⟨j, rfl⟩ : ∃ j, d = j+3 := ⟨d-3, by omega⟩
      have gg := mixed_step (n := n) (by omega) rep (j+2) (by omega) (by omega)
      have pp := mixed_step (n := n) (by omega) repP (j+2) (by omega) (by omega)
      change secondDifference p (j+2) = secondDifference p (j+2-2) at pp
      have jbound : (if j=0 then 1 else j-1) < j+3 := by split <;> omega
      simp only [secondDifference, show j+2 ≠ 0 by omega, ite_false,
        show j+2-1=j+1 by omega, show j+2-2=j by omega] at gg pp
      rw [smaller _ (by omega : j+2 < j+3) (by omega),
        smaller _ (by omega : j+1 < j+3) (by omega),
        smaller _ jbound (by omega),
        smaller _ (by omega : j < j+3) (by omega)] at gg
      linarith

theorem fixed_size_metaconcept_intersection (n : ℕ) (atLeastFive : 5 ≤ n) (g : ℕ → ℝ) :
    cladeRepresentable n g ↔
      ∃ A B C E : ℝ, ∀ d ≤ n-2,
        g d = polynomial A B C d + if d = n-2 then E else 0 := by
  constructor
  · intro rep
    obtain ⟨A, B, C, interior⟩ := interior_coefficients n atLeastFive g rep
    refine ⟨A, B, C, g (n-2) - polynomial A B C (n-2), fun d hd => ?_⟩
    by_cases last : d = n-2
    · subst d
      simp
    · simp [last, interior d (by omega)]
  · rintro ⟨A, B, C, E, formula⟩
    exact polynomial_with_tail (by omega) A B C E formula

private theorem coefficients_unique {A B C A' B' C' : ℝ}
    (atZero : polynomial A B C 0 = polynomial A' B' C' 0)
    (atOne : polynomial A B C 1 = polynomial A' B' C' 1)
    (atTwo : polynomial A B C 2 = polynomial A' B' C' 2) :
    A = A' ∧ B = B' ∧ C = C' := by
  norm_num [polynomial, paritySign] at atZero atOne atTwo
  exact ⟨by linarith, by linarith, by linarith⟩

theorem fixed_size_coefficients_unique {n : ℕ} (hn : 5 ≤ n) (g : ℕ → ℝ)
    (A B C E A' B' C' E' : ℝ)
    (first : ∀ d ≤ n-2, g d = polynomial A B C d + if d = n-2 then E else 0)
    (second : ∀ d ≤ n-2, g d = polynomial A' B' C' d + if d = n-2 then E' else 0) :
    A = A' ∧ B = B' ∧ C = C' ∧ E = E' := by
  have interior (d : ℕ) (hd : d ≤ 2) : polynomial A B C d = polynomial A' B' C' d := by
    simpa [show d ≠ n-2 by omega] using
      (first d (by omega)).symm.trans (second d (by omega))
  obtain ⟨rfl, rfl, rfl⟩ := coefficients_unique
    (interior 0 (by omega)) (interior 1 (by omega)) (interior 2 (by omega))
  refine ⟨rfl, rfl, rfl, ?_⟩
  have edge := (first (n-2) le_rfl).symm.trans (second (n-2) le_rfl)
  simp at edge
  exact edge

private theorem tree_at_most_one (T : Tree) (small : size T < 2) : T = .leaf := by
  cases T with
  | leaf => rfl
  | node l r =>
    have h := size_pos l
    have k := size_pos r
    simp only [size] at small
    omega

private theorem small_size_representation {n : ℕ} (small : n < 3) (g : ℕ → ℝ) :
    cladeRepresentable n g := by
  refine ⟨fun _ => g 0, fun T hT => ?_⟩
  cases T with
  | leaf => rfl
  | node l r =>
    have hl := size_pos l
    have hr := size_pos r
    simp only [size] at hT
    rw [tree_at_most_one l (by omega), tree_at_most_one r (by omega)]
    rfl

theorem small_metaconcepts_representable (n : ℕ) (hn : n ≤ 4) (g : ℕ → ℝ) :
    cladeRepresentable n g := by
  by_cases small : n < 3
  · exact small_size_representation small g
  · let B := (g 0 - g 1)/2
    let C := (g 0 + g 1)/2
    refine polynomial_with_tail (by omega) 0 B C (g (n-2) - polynomial 0 B C (n-2)) ?_
    intro d hd
    by_cases endValue : d = n-2
    · subst d
      simp
    · have cases : d = 0 ∨ d = 1 := by omega
      rcases cases with rfl | rfl <;> simp [endValue, polynomial, paritySign, B, C] <;> ring

theorem all_sizes_metaconcept_intersection (g : ℕ → ℝ) :
    (∀ n, 1 ≤ n → cladeRepresentable n g) ↔
      ∃ A B C : ℝ, ∀ d, g d = polynomial A B C d := by
  constructor
  · intro rep
    obtain ⟨A, B, C, first⟩ := interior_coefficients 5 (by omega) g (rep 5 (by omega))
    refine ⟨A, B, C, fun d => ?_⟩
    obtain ⟨A', B', C', later⟩ :=
      interior_coefficients (d+5) (by omega) g (rep (d+5) (by omega))
    obtain ⟨rfl, rfl, rfl⟩ := coefficients_unique
      ((first 0 (by omega)).symm.trans (later 0 (by omega)))
      ((first 1 (by omega)).symm.trans (later 1 (by omega)))
      ((first 2 (by omega)).symm.trans (later 2 (by omega)))
    exact later d (by omega)
  · rintro ⟨A, B, C, formula⟩ n _
    by_cases small : n < 3
    · exact small_size_representation small g
    · apply polynomial_with_tail (by omega) A B C 0
      intro d _
      simpa using formula d

end MetaconceptTolls
