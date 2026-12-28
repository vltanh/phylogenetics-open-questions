module

public import LocalIndel.Defs

@[expose] public section

open scoped BigOperators
open Classical

namespace LocalIndel

theorem fill_stabilizes
    (start inner d : Grid) (hrow : ∀ j, inner 0 j = 0) (steps i j : ℕ) (hi : i < steps) :
    fill start inner d steps i j = fill start inner d (steps+1) i j := by
  induction steps generalizing i j with
  | zero => omega
  | succ k ih =>
    change d i j * (start i j + convolution (fill start inner d k) inner i j) =
      d i j * (start i j + convolution (fill start inner d (k+1)) inner i j)
    congr 2
    unfold convolution
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v _
    by_cases heq : u = i
    · subst u
      simp [hrow]
    · have hu' := Finset.mem_range.mp hu
      rw [ih u v (by omega)]

theorem forward_fixed_on_rectangle
    (m : ℕ) (K : Tables) (hK : Causal K) (s d : Grid) (i j : ℕ) (hi : i ≤ m) :
    forward m K s d i j =
      d i j * (convolution s K.leading i j + convolution (forward m K s d) K.internal i j) := by
  exact fill_stabilizes _ _ _ (fun k => (hK.2 k).2) (m+1) i j (Nat.lt_succ_of_le hi)

theorem backward_fixed_on_rectangle
    (m n : ℕ) (K : Tables) (hK : Causal K) (t d : Grid) (i j : ℕ) (hi : i ≤ m) :
    backward m n K t d i j =
      reflect m n d i j *
        (convolution t K.trailing i j + convolution (backward m n K t d) K.internal i j) := by
  exact fill_stabilizes _ _ _ (fun k => (hK.2 k).2) (m+1) i j (Nat.lt_succ_of_le hi)

theorem convolution_monotone (a a' b b' : Grid)
    (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ a' i j)
    (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ b' i j) (i j : ℕ) :
    0 ≤ convolution a b i j ∧ convolution a b i j ≤ convolution a' b' i j := by
  unfold convolution
  constructor
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (ha u v).1 (hb (i-u) (j-v)).1
  · exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul (ha u v).2 (hb (i-u) (j-v)).2 (hb (i-u) (j-v)).1
        ((ha u v).1.trans (ha u v).2)

theorem fill_monotone (start start' inner inner' d : Grid)
    (hstart : ∀ i j, 0 ≤ start i j ∧ start i j ≤ start' i j)
    (hinner : ∀ i j, 0 ≤ inner i j ∧ inner i j ≤ inner' i j)
    (hd : ∀ i j, 0 ≤ d i j) (steps : ℕ) :
    ∀ i j, 0 ≤ fill start inner d steps i j ∧
      fill start inner d steps i j ≤ fill start' inner' d steps i j := by
  induction steps with
  | zero => intro i j; simp [fill]
  | succ k ih =>
    intro i j
    simp only [fill]
    have hm := convolution_monotone _ _ _ _ ih hinner i j
    exact ⟨mul_nonneg (hd i j) (add_nonneg (hstart i j).1 hm.1),
      mul_le_mul_of_nonneg_left (add_le_add (hstart i j).2 hm.2) (hd i j)⟩

theorem cut_masses_sum_to_total
    (m n : ℕ) (K : Tables) (s t d : Grid) :
    (∑ p, beginMass m n K s t d p) = allMass m n K s t d ∧
      (∑ p, endMass m n K s t d p) = allMass m n K s t d := by
  have partition (cut : Cell m n → Cell m n → Cell m n) :
      (∑ p, sumRoutes m n (fun a b f => if cut a b = p then alignmentWeight K s t d a b f else 0)) =
        allMass m n K s t d := by
    unfold sumRoutes allMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp
  exact ⟨partition (fun a _ => a), partition (fun _ b => b)⟩

theorem matchSuffix_split_at_mark
    {m n : ℕ} (K : Tables) (d : Grid) (ending curr mark : Cell m n)
    (earlier later : List (Cell m n)) :
    matchSuffix K d ending curr (earlier ++ mark :: later) =
      segmentThroughMatch K d mark curr earlier * matchSuffix K d ending mark later := by
  induction earlier generalizing curr with
  | nil =>
    simp only [List.nil_append, matchSuffix, segmentThroughMatch]
    split <;> simp
  | cons x xs ih =>
    simp only [List.cons_append, matchSuffix, segmentThroughMatch]
    split
    · simp only [ih, mul_assoc]
    · simp

theorem no_match_end_mass (m n : ℕ) (K : Tables) (s t d : Grid) (p : Cell m n) :
    (∑ a : Cell m n, alignmentWeight K s t d a p []) =
      atCell (convolution s K.unmatched) p * atCell (reflect m n t) p := by
  let i := p.1.val
  let j := p.2.val
  let term (u v : ℕ) := s u v * K.unmatched (i-u) (j-v) * t (m-i) (n-j)
  have hi : i < m+1 := p.1.isLt
  have hj : j < n+1 := p.2.isLt
  rw [Fintype.sum_prod_type]
  have hbody (u : Fin (m+1)) (v : Fin (n+1)) :
      alignmentWeight K s t d (u,v) p [] =
        if u.val ≤ i ∧ v.val ≤ j then term u.val v.val else 0 := by
    simp only [alignmentWeight, weakAfter, Fin.le_def, atCell, delta]
    by_cases h : u.val ≤ i ∧ v.val ≤ j
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp [term, i, j]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  simp_rw [hbody]
  have hinner (u : ℕ) :
      (∑ v : Fin (n+1), if u ≤ i ∧ v.val ≤ j then term u v.val else 0) =
        ∑ v ∈ Finset.range (n+1), if u ≤ i ∧ v ≤ j then term u v else 0 :=
    Fin.sum_univ_eq_sum_range (fun v => if u ≤ i ∧ v ≤ j then term u v else 0) (n+1)
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range
    (fun u => ∑ v ∈ Finset.range (n+1), if u ≤ i ∧ v ≤ j then term u v else 0) (m+1)]
  have trim (a b : ℕ) (h : a ≤ b) (f : ℕ → ℝ) :
      (∑ x ∈ Finset.range (b+1), if x ≤ a then f x else 0) =
        ∑ x ∈ Finset.range (a+1), f x := by
    calc
      _ = ∑ x ∈ Finset.range (a+1), (if x ≤ a then f x else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ h))
        intro x _ hx
        simp [Finset.mem_range] at hx
        simp [hx]
      _ = _ := Finset.sum_congr rfl (fun x hx => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hx)))
  have htrim (u : ℕ) :
      (∑ v ∈ Finset.range (n+1), if u ≤ i ∧ v ≤ j then term u v else 0) =
        if u ≤ i then ∑ v ∈ Finset.range (j+1), term u v else 0 := by
    by_cases hu : u ≤ i
    · simpa [hu] using trim j n (Nat.le_of_lt_succ hj) (term u)
    · simp [hu]
  simp_rw [htrim]
  rw [trim i m (Nat.le_of_lt_succ hi)]
  change (∑ u ∈ Finset.range (i+1), ∑ v ∈ Finset.range (j+1), term u v) =
    (∑ u ∈ Finset.range (i+1), ∑ v ∈ Finset.range (j+1),
      s u v * K.unmatched (i-u) (j-v)) * t (m-i) (n-j)
  simp [term, Finset.sum_mul]

theorem dividedTotal_monotone (m n : ℕ) (K K' : Tables) (s t d : Grid)
    (hleading : ∀ i j, 0 ≤ K.leading i j ∧ K.leading i j ≤ K'.leading i j)
    (hinternal : ∀ i j, 0 ≤ K.internal i j ∧ K.internal i j ≤ K'.internal i j)
    (htrailing : ∀ i j, 0 ≤ K.trailing i j ∧ K.trailing i j ≤ K'.trailing i j)
    (hunmatched : ∀ i j, 0 ≤ K.unmatched i j ∧ K.unmatched i j ≤ K'.unmatched i j)
    (hs : ∀ i j, 0 ≤ s i j) (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ i j, 0 ≤ d i j) :
    dividedTotal m n K s t d ≤ dividedTotal m n K' s t d := by
  have dot_le (a a' b b' : Grid)
      (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ a' i j)
      (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ b' i j) : dot m n a b ≤ dot m n a' b' := by
    unfold dot
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul (ha i j).2 (hb i j).2 (hb i j).1 ((ha i j).1.trans (ha i j).2)
  have hs' : ∀ i j, 0 ≤ s i j ∧ s i j ≤ s i j := fun i j => ⟨hs i j, le_rfl⟩
  have ht' : ∀ i j, 0 ≤ t i j ∧ t i j ≤ t i j := fun i j => ⟨ht i j, le_rfl⟩
  unfold dividedTotal forward
  exact add_le_add
    (dot_le _ _ _ _ (fill_monotone _ _ _ _ _ (convolution_monotone _ _ _ _ hs' hleading)
      hinternal hd _) (fun i j => convolution_monotone _ _ _ _ ht' htrailing (m-i) (n-j)))
    (dot_le _ _ _ _ (convolution_monotone _ _ _ _ hs' hunmatched) (fun i j => ht' (m-i) (n-j)))

theorem bracket_variational_bound
    {ι : Type*} [Fintype ι] (lower actual upper : ι → ℝ)
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ actual i ∧ actual i ≤ upper i)
    (hpos : 0 < ∑ i, lower i) :
    variationalBound lower actual ≤ 1 - (∑ i, lower i) / (∑ i, upper i) := by
  let L := ∑ i, lower i
  let A := ∑ i, actual i
  let U := ∑ i, upper i
  have hLA : L ≤ A := Finset.sum_le_sum (fun i _ => (h i).2.1)
  have hAU : A ≤ U := Finset.sum_le_sum (fun i _ => (h i).2.2)
  have hL : 0 < L := hpos
  have hA : 0 < A := hL.trans_le hLA
  have hscale : 0 ≤ 1/L - 1/A := sub_nonneg.mpr (one_div_le_one_div_of_le hL hLA)
  have hpoint (i : ι) :
      |actual i / A - lower i / L| ≤ (actual i-lower i)/A + lower i * (1/L - 1/A) := by
    have heq : actual i / A - lower i / L = (actual i-lower i)/A - lower i * (1/L - 1/A) := by
      ring
    have hp := div_nonneg (sub_nonneg.mpr (h i).2.1) hA.le
    have hq := mul_nonneg (h i).1 hscale
    rw [heq, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hp, abs_of_nonneg hq])
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  change (∑ i, |actual i / A - lower i / L|) / 2 ≤ 1 - L / U
  calc
    _ ≤ (∑ i, ((actual i-lower i)/A + lower i*(1/L-1/A))) / 2 :=
      div_le_div_of_nonneg_right hsum (by norm_num)
    _ = 1 - L/A := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change ((A-L)/A + L*(1/L-1/A))/2 = _
      field_simp [ne_of_gt hL, ne_of_gt hA]
      ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left hL.le hA hAU) 1

end LocalIndel
