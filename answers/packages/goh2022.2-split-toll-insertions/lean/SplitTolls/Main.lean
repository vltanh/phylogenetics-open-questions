module

public import SplitTolls.Defs

@[expose] public section

namespace SplitTolls

open scoped BigOperators

private theorem positive_leaves (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ia ib => simp only [leaves]; omega

theorem number_of_insertions (t : Tree) :
    (insertions t).length = 2 * leaves t - 1 := by
  induction t with
  | leaf => decide
  | fork a b ia ib =>
    have ha := positive_leaves a
    have hb := positive_leaves b
    simp only [insertions, List.length_cons, List.length_append, List.length_map, leaves, ia, ib]
    omega

private theorem insertion_leaf_count {t u : Tree} (h : u ∈ insertions t) :
    leaves u = leaves t + 1 := by
  induction t generalizing u with
  | leaf =>
    simp only [insertions, List.mem_singleton] at h
    subst u
    decide
  | fork a b ia ib =>
    simp only [insertions, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rfl
    · simp only [leaves, ia hv]
      omega
    · simp only [leaves, ib hv]
      omega

private theorem length_cast (t : Tree) : ((insertions t).length : ℚ) = 2 * (leaves t : ℚ) - 1 := by
  rw [number_of_insertions, Nat.cast_sub (by have h := positive_leaves t; omega)]
  push_cast
  rfl

private theorem sum_map_offset {α : Type} (xs : List α) (f : α → ℚ) (c : ℚ) :
    (xs.map (fun u => f u + c)).sum = (xs.map f).sum + (xs.length : ℚ) * c := by
  rw [List.sum_map_add]
  simp [nsmul_eq_mul]

private theorem inserted_left (f : Toll) (a b : Tree) :
    ((insertions a).map (fun u => score f (.fork u b))).sum =
      ((insertions a).map (score f)).sum +
        (2 * (leaves a : ℚ) - 1) * (score f b + f (leaves a + 1) (leaves b)) := by
  have hl : (insertions a).map (fun u => score f (.fork u b)) =
      (insertions a).map (fun u => score f u + (score f b + f (leaves a + 1) (leaves b))) := by
    apply List.map_congr_left
    intro u hu
    simp [score, insertion_leaf_count hu, add_assoc]
  rw [hl, sum_map_offset, length_cast]

private theorem inserted_right (f : Toll) (a b : Tree) :
    ((insertions b).map (fun u => score f (.fork a u))).sum =
      ((insertions b).map (score f)).sum +
        (2 * (leaves b : ℚ) - 1) * (score f a + f (leaves a) (leaves b + 1)) := by
  have hl : (insertions b).map (fun u => score f (.fork a u)) =
      (insertions b).map (fun u => score f u + (score f a + f (leaves a) (leaves b + 1))) := by
    apply List.map_congr_left
    intro u hu
    simp only [score, insertion_leaf_count hu]
    ac_rfl
  rw [hl, sum_map_offset, length_cast]

private theorem score_step (f : Toll) (t : Tree) :
    ((insertions t).map (score f)).sum =
      (2 * (leaves t : ℚ) - 1) * score f t + score (stepToll f) t + (leaves t : ℚ) * f 1 1 := by
  induction t with
  | leaf => simp [insertions, score, leaves]
  | fork a b ia ib =>
    simp only [insertions, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]
    rw [inserted_left, inserted_right, ia, ib]
    simp only [score, leaves, stepToll, Nat.cast_add]
    ring

theorem one_step (x : State) (t : Tree) :
    ((insertions t).map (observe x)).sum =
      (2 * (leaves t : ℚ) - 1) * observe x t + observe (op x) t := by
  have hs : (insertions t).map (observe x) =
      (insertions t).map (fun u => score x.1 u + (x.2.1 * (leaves t + 1 : ℕ) + x.2.2)) := by
    apply List.map_congr_left
    intro u hu
    simp only [observe, insertion_leaf_count hu, add_assoc]
  rw [hs, sum_map_offset, length_cast, score_step]
  simp only [observe, op, Nat.cast_add, Nat.cast_one]
  ring

private theorem observe_smul (k : ℚ) (x : State) (t : Tree) :
    observe (k • x) t = k * observe x t := by
  have hs : score (k • x.1) t = k * score x.1 t := by
    induction t with
    | leaf => simp [score]
    | fork a b ia ib =>
      simp only [score, Pi.smul_apply, smul_eq_mul, ia, ib]
      ring
  change score (k • x.1) t + (k * x.2.1) * leaves t + k * x.2.2 =
    k * (score x.1 t + x.2.1 * leaves t + x.2.2)
  rw [hs]
  ring

private theorem multiplier_succ (n r lam : ℕ) :
    multiplier n (r + 1) lam =
      (2 * (n : ℚ) - 1 + lam) / (2 * (n : ℚ) - 1) * multiplier (n + 1) r lam := by
  unfold multiplier
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show n + (i + 1) = n + 1 + i by omega]

private theorem sum_map_scale {α : Type} (xs : List α) (f : α → ℚ) (k : ℚ) :
    (xs.map (fun u => k * f u)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, mul_add]

theorem eigenmode_mean (x : State) (lambda r : ℕ) (t : Tree)
    (h : op x = (lambda : ℚ) • x) :
    growMean (observe x) r t = multiplier (leaves t) r lambda * observe x t := by
  induction r generalizing t with
  | zero => simp [growMean, multiplier]
  | succ r ih =>
    have hl : (insertions t).map (growMean (observe x) r) =
        (insertions t).map (fun u => multiplier (leaves t + 1) r lambda * observe x u) := by
      apply List.map_congr_left
      intro u hu
      rw [ih, insertion_leaf_count hu]
    rw [growMean, hl, sum_map_scale, one_step, h, observe_smul, length_cast, multiplier_succ]
    have hn := positive_leaves t
    have hne : 2 * (leaves t : ℚ) - 1 ≠ 0 := by
      have hcast : (1 : ℚ) ≤ leaves t := by exact_mod_cast hn
      linarith
    field_simp

private theorem observe_add (x y : State) (t : Tree) :
    observe (x + y) t = observe x t + observe y t := by
  have hs : score (x.1 + y.1) t = score x.1 t + score y.1 t := by
    induction t with
    | leaf => simp [score]
    | fork a b ia ib =>
      simp only [score, Pi.add_apply, ia, ib]
      ring
  change score (x.1 + y.1) t + (x.2.1 + y.2.1) * leaves t + (x.2.2 + y.2.2) = _
  rw [hs]
  unfold observe
  ring

private theorem growMean_add (f g : Tree → ℚ) (r : ℕ) (t : Tree) :
    growMean (fun u => f u + g u) r t = growMean f r t + growMean g r t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [growMean, growMean, growMean]
    rw [show growMean (fun u => f u + g u) r =
      (fun u => growMean f r u + growMean g r u) from funext ih]
    rw [List.sum_map_add, add_div]

theorem finite_mode_mean (modes : List (ℕ × State)) (r : ℕ) (t : Tree)
    (h : ∀ m ∈ modes, op m.2 = (m.1 : ℚ) • m.2) :
    growMean (observe ((modes.map Prod.snd).sum)) r t =
      (modes.map (fun m => multiplier (leaves t) r m.1 * observe m.2 t)).sum := by
  induction modes with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have hs (u : Tree) : score (0 : Toll) u = 0 := by
      induction u with
      | leaf => rfl
      | fork a b ia ib => simp [score, ia, ib]
    have hz : observe (0 : State) = fun _ => 0 := by
      funext u
      change score (0 : Toll) u + (0 : ℚ) * leaves u + 0 = 0
      rw [hs]
      ring
    rw [hz]
    induction r generalizing t with
    | zero => rfl
    | succ r ih =>
      rw [growMean, show growMean (fun _ : Tree => (0 : ℚ)) r = (fun _ => 0) from funext ih]
      simp
  | cons a tail ih =>
    have ha := h a (by simp)
    have htail : ∀ m ∈ tail, op m.2 = (m.1 : ℚ) • m.2 :=
      fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.sum_cons]
    rw [show observe (a.2 + (tail.map Prod.snd).sum) =
      (fun u => observe a.2 u + observe (tail.map Prod.snd).sum u) from funext (observe_add _ _)]
    rw [growMean_add, eigenmode_mean _ _ _ _ ha, ih htail]

private def quadraticModes : List (ℕ × State) :=
  [(1, (fun _ _ => 1/4), -1/4, 1/4),
   (2, 0, 1, -1/2),
   (4, (fun a b => -4 * a * b), -2, 1/2),
   (5, (fun a b => ((a : ℚ) + b)^2 - 1/4), 5/4, -1/4)]

private def quarticModes : List (ℕ × State) :=
  [(1, (fun _ _ => 1/16), -1/16, 1/16),
   (2, 0, 1, -1/2),
   (4, (fun a b => -16 * a * b), -8, 2),
   (5, (fun a b => (5/2) * ((a : ℚ) + b)^2 - 5/8), 25/8, -5/8),
   (6, (fun a b => 24 * a * b * (1 + a + b)), 18, -3),
   (7, (fun a b => -4 * ((a : ℚ) + b)^3 - 6 * ((a : ℚ) + b)^2 + a + b + 3/2), -21/2, 3/2),
   (8, (fun a b => -8 * a * b * ((a : ℚ)^2 + (b : ℚ)^2 + 3 * (a + b) + 1)), -12, 3/2),
   (9, (fun a b => ((a : ℚ) + b)^4 + 4 * ((a : ℚ) + b)^3 +
     (7/2) * ((a : ℚ) + b)^2 - a - b - 15/16), 135/16, -15/16)]

private theorem eigen_from_equations (x : State) (l : ℕ)
    (hf : ∀ a b, stepToll x.1 a b = (l : ℚ) * x.1 a b)
    (hc : x.1 1 1 + 2 * x.2.1 = (l : ℚ) * x.2.1)
    (hb : -x.2.1 = (l : ℚ) * x.2.2) : op x = (l : ℚ) • x := by
  change (stepToll x.1, x.1 1 1 + 2 * x.2.1, -x.2.1) =
    ((l : ℚ) • x.1, (l : ℚ) * x.2.1, (l : ℚ) * x.2.2)
  exact Prod.ext (funext fun a => funext fun b => hf a b) (Prod.ext hc hb)

private theorem quad_eigen (m : ℕ × State) (h : m ∈ quadraticModes) :
    op m.2 = (m.1 : ℚ) • m.2 := by
  simp [quadraticModes] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    apply eigen_from_equations <;>
    first | (intro a b; (first | solve | simp [stepToll, Nat.cast_add] | (simp [stepToll, Nat.cast_add]; ring))) | norm_num

private theorem quartic_eigen (m : ℕ × State) (h : m ∈ quarticModes) :
    op m.2 = (m.1 : ℚ) • m.2 := by
  simp [quarticModes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply eigen_from_equations <;>
    first | (intro a b; (first | solve | simp [stepToll, Nat.cast_add] | (simp [stepToll, Nat.cast_add]; ring))) | norm_num

private theorem quad_sum : (quadraticModes.map Prod.snd).sum = (evenScore 2, 0, 0) := by
  apply Prod.ext
  · funext a b
    norm_num [quadraticModes, evenScore, Pi.add_apply]
    ring
  · norm_num [quadraticModes]

private theorem quartic_sum : (quarticModes.map Prod.snd).sum = (evenScore 4, 0, 0) := by
  apply Prod.ext
  · funext a b
    norm_num [quarticModes, evenScore, Pi.add_apply]
    ring
  · norm_num [quarticModes]

theorem power_means (r : ℕ) :
    growMean (score (evenScore 2)) r .leaf =
      multiplier 1 r 2 / 2 - 3 * multiplier 1 r 4 / 2 + multiplier 1 r 5 ∧
    growMean (score (evenScore 4)) r .leaf =
      multiplier 1 r 2 / 2 - 6 * multiplier 1 r 4 + 5 * multiplier 1 r 5 / 2 +
      15 * multiplier 1 r 6 - 9 * multiplier 1 r 7 - 21 * multiplier 1 r 8 / 2 +
      15 * multiplier 1 r 9 / 2 := by
  have h₂ := finite_mode_mean quadraticModes r .leaf quad_eigen
  have h₄ := finite_mode_mean quarticModes r .leaf quartic_eigen
  rw [quad_sum] at h₂
  rw [quartic_sum] at h₄
  have ho (d : ℕ) : observe (evenScore d, 0, 0) = score (evenScore d) := by
    funext u
    simp [observe]
  rw [ho] at h₂ h₄
  constructor
  · rw [h₂]
    norm_num [quadraticModes, observe, score, leaves]
    ring
  · rw [h₄]
    norm_num [quarticModes, observe, score, leaves]
    ring

end SplitTolls
