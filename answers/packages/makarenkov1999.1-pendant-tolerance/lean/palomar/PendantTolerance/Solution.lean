import Mathlib

namespace PendantToleranceChallenge

noncomputable section

structure Observation where
  weight : ℝ
  residual : ℝ
  towardOtherSide : Bool

structure Moments where
  W : ℝ
  R : ℝ
  U : ℝ

def collect (xs : List Observation) : Moments :=
  ⟨(xs.map Observation.weight).sum, (xs.map fun a => a.weight * a.residual).sum,
    (xs.map fun a => a.weight * a.residual ^ 2).sum⟩

def shift (m : Moments) (length : ℝ) : Moments :=
  ⟨m.W, m.R - length * m.W, m.U - 2 * length * m.R + length ^ 2 * m.W⟩

theorem shift_moments (xs : List Observation) (length : ℝ) :
    collect (xs.map fun x => {x with residual := x.residual - length}) =
      shift (collect xs) length := by
  induction xs with
  | nil => simp [collect, shift]
  | cons a xs ih =>
    have r := congrArg Moments.R ih
    have u := congrArg Moments.U ih
    simp [collect, shift, List.map_map, Function.comp_def] at r u
    simp [collect, shift, List.map_map, Function.comp_def, r, u] <;> ring <;> simp

def sign (a : Observation) : ℝ := if a.towardOtherSide then -1 else 1

structure Quad where
  W : ℝ
  S : ℝ
  R : ℝ
  P : ℝ
  U : ℝ

def polynomial (q : Quad) (t h : ℝ) : ℝ :=
  q.U + q.W * (t ^ 2 + h ^ 2) + 2 * q.S * t * h - 2 * q.P * t - 2 * q.R * h

def quad (xs : List Observation) : Quad :=
  let m := collect xs
  ⟨m.W, (xs.map fun a => a.weight * sign a).sum, m.R,
    (xs.map fun a => a.weight * sign a * a.residual).sum, m.U⟩

def directLoss (xs : List Observation) (t h : ℝ) : ℝ :=
  (xs.map fun a => a.weight * (a.residual - sign a * t - h) ^ 2).sum

theorem loss_polynomial (xs : List Observation) (t h : ℝ) :
    directLoss xs t h = polynomial (quad xs) t h := by
  induction xs with
  | nil => simp [directLoss, polynomial, quad, collect]
  | cons a xs ih =>
    simp only [directLoss, polynomial, quad, collect] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    cases other : a.towardOtherSide
    · rw [show sign a = 1 by simp [sign, other]]
      linear_combination ih
    · rw [show sign a = -1 by simp [sign, other]]
      linear_combination ih

def clip (x l : ℝ) : ℝ := min l (max 0 x)

def feasible (l : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ l ∧ 0 ≤ p.2

def edgeCandidates (q : Quad) (l : ℝ) : List (ℝ × ℝ) := by
  classical
  exact
    if q.W = 0 then [(0, 0)] else
      let det := q.W ^ 2 - q.S ^ 2
      let interior := ((q.W * q.P - q.S * q.R) / det, (q.W * q.R - q.S * q.P) / det)
      [(0, max 0 (q.R / q.W)), (l, max 0 ((q.R - q.S * l) / q.W)),
        (clip (q.P / q.W) l, 0)] ++
        if 0 < det ∧ feasible l interior then [interior] else []

def lexLE (x y : ℝ × ℝ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

private theorem quad_weights (xs : List Observation) (hw : ∀ a ∈ xs, 0 ≤ a.weight) :
    0 ≤ (quad xs).W ∧ -(quad xs).W ≤ (quad xs).S ∧ (quad xs).S ≤ (quad xs).W := by
  induction xs with
  | nil => simp [quad, collect]
  | cons a xs ih =>
    obtain ⟨nonneg, lo, hi⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := hw a List.mem_cons_self
    simp only [quad, collect, List.map_cons, List.sum_cons] at *
    have aside : a.weight * sign a = a.weight ∨ a.weight * sign a = -a.weight := by
      cases h : a.towardOtherSide <;> simp [sign, h]
    rcases aside with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem loss_of_zero_weight (xs : List Observation) (hw : ∀ a ∈ xs, 0 ≤ a.weight)
    (hzero : (quad xs).W = 0) (t h : ℝ) : directLoss xs t h = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail : ∀ b ∈ xs, 0 ≤ b.weight := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have wa := hw a List.mem_cons_self
    have wt := (quad_weights xs tail).1
    simp only [quad, collect, List.map_cons, List.sum_cons] at hzero wt
    have a0 : a.weight = 0 := by linarith
    have t0 : (quad xs).W = 0 := by simpa [quad, collect, a0] using hzero
    change a.weight * (a.residual - sign a * t - h) ^ 2 + directLoss xs t h = 0
    rw [a0, zero_mul, zero_add, ih tail t0]

private def bestHeight (q : Quad) (t : ℝ) : ℝ :=
  max 0 ((q.R - q.S * t) / q.W)

private theorem height_minimum (q : Quad) (w : 0 < q.W) (t h : ℝ) (hh : 0 ≤ h) :
    polynomial q t (bestHeight q t) ≤ polynomial q t h ∧
      (polynomial q t h ≤ polynomial q t (bestHeight q t) → h = bestHeight q t) := by
  let c := (q.R - q.S * t) / q.W
  have wc : c * q.W = q.R - q.S * t := div_mul_cancel₀ _ w.ne'
  have loss : polynomial q t h - polynomial q t (max 0 c) =
      q.W * (h - max 0 c) * (h + max 0 c - 2 * c) := by
    unfold polynomial
    linear_combination 2 * (h - max 0 c) * wc
  have product : 0 ≤ (h - max 0 c) * (h + max 0 c - 2 * c) := by
    rcases le_or_gt c 0 with hneg | hpos
    · rw [max_eq_left hneg]
      exact mul_nonneg (by linarith) (by linarith)
    · rw [max_eq_right hpos.le]
      have square : (h - c) * (h + c - 2 * c) = (h - c) ^ 2 := by ring
      rw [square]
      exact sq_nonneg _
  constructor
  · change polynomial q t (max 0 c) ≤ polynomial q t h
    rw [← sub_nonneg, loss, mul_assoc]
    exact mul_nonneg w.le product
  · change polynomial q t h ≤ polynomial q t (max 0 c) → h = max 0 c
    intro hx
    by_contra different
    have positive : 0 < (h - max 0 c) * (h + max 0 c - 2 * c) := by
      rcases le_or_gt c 0 with hneg | hpos
      · rw [max_eq_left hneg] at different ⊢
        have hp : 0 < h := lt_of_le_of_ne hh (fun eq => different eq.symm)
        exact mul_pos (by linarith) (by linarith)
      · rw [max_eq_right hpos.le] at different ⊢
        have square : (h - c) * (h + c - 2 * c) = (h - c) ^ 2 := by ring
        rw [square]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr different)
    have : 0 < polynomial q t h - polynomial q t (max 0 c) := by
      rw [loss, mul_assoc]
      exact mul_pos w positive
    linarith

private theorem location_minimum (q : Quad) (w : 0 < q.W) (l h t : ℝ) (ht : t ∈ Set.Icc 0 l) :
    let c := (q.P - q.S * h) / q.W
    polynomial q (clip c l) h ≤ polynomial q t h ∧
      (polynomial q t h ≤ polynomial q (clip c l) h → t = clip c l) := by
  let c := (q.P - q.S * h) / q.W
  have wc : c * q.W = q.P - q.S * h := div_mul_cancel₀ _ w.ne'
  have loss : polynomial q t h - polynomial q (clip c l) h =
      q.W * (t - clip c l) * (t + clip c l - 2 * c) := by
    unfold polynomial
    linear_combination 2 * (t - clip c l) * wc
  have product (different : t ≠ clip c l) : 0 < (t - clip c l) * (t + clip c l - 2 * c) := by
    unfold clip at *
    rcases le_or_gt c 0 with hneg | hpos
    · rw [max_eq_left hneg, min_eq_right (ht.1.trans ht.2)] at different ⊢
      have tp := lt_of_le_of_ne ht.1 different.symm
      exact mul_pos (by linarith) (by linarith)
    · rw [max_eq_right hpos.le] at different ⊢
      rcases le_or_gt l c with high | low
      · rw [min_eq_left high] at different ⊢
        have tp := lt_of_le_of_ne ht.2 different
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [min_eq_right low.le] at different ⊢
        have square : (t - c) * (t + c - 2 * c) = (t - c) ^ 2 := by ring
        rw [square]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  change polynomial q (clip c l) h ≤ polynomial q t h ∧ _
  by_cases eq : t = clip c l
  · exact ⟨by rw [eq], fun _ => eq⟩
  · have positive : 0 < polynomial q t h - polynomial q (clip c l) h := by
      rw [loss, mul_assoc]
      exact mul_pos w (product eq)
    exact ⟨by linarith, fun hmin => (by linarith : False).elim⟩

private theorem lex_minimum_exists (q : Quad) (w : 0 < q.W) (l : ℝ) (hl : 0 ≤ l) :
    ∃ p : ℝ × ℝ, feasible l p ∧
      ∀ z, feasible l z → lexLE (polynomial q p.1 p.2, p.2) (polynomial q z.1 z.2, z.2) := by
  let f := fun t => polynomial q t (bestHeight q t)
  have hc : Continuous (bestHeight q) := by unfold bestHeight; fun_prop
  have hf : Continuous f := by dsimp [f, polynomial]; fun_prop
  obtain ⟨t₀, ht₀, m₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hl) hf.continuousOn
  let minimizers := Set.Icc 0 l ∩ {t | f t = f t₀}
  have compact : IsCompact minimizers := isCompact_Icc.inter_right
    (isClosed_eq hf continuous_const)
  obtain ⟨t, ht, mt⟩ := compact.exists_isMinOn ⟨t₀, ht₀, rfl⟩ hc.continuousOn
  refine ⟨(t, bestHeight q t), ⟨ht.1.1, ht.1.2, le_max_left _ _⟩, ?_⟩
  rintro ⟨u, h⟩ hz
  have edge := height_minimum q w u h hz.2.2
  have right := m₀ (show u ∈ Set.Icc 0 l from ⟨hz.1, hz.2.1⟩)
  have left : f t = f t₀ := ht.2
  change f t₀ ≤ f u at right
  have huCost : f u ≤ polynomial q u h := edge.1
  change f t < polynomial q u h ∨ (f t = polynomial q u h ∧ bestHeight q t ≤ h)
  rcases lt_or_eq_of_le (left.le.trans (right.trans huCost)) with strict | tied
  · exact Or.inl strict
  have hu : f u = f t₀ := le_antisymm (by linarith) right
  have atHeight : h = bestHeight q u := edge.2 (by linarith)
  exact Or.inr ⟨tied, atHeight ▸ mt (show u ∈ minimizers from ⟨⟨hz.1, hz.2.1⟩, hu⟩)⟩

theorem edge_certificate (xs : List Observation) (hw : ∀ a ∈ xs, 0 ≤ a.weight)
    (l : ℝ) (hl : 0 ≤ l) :
    ∃ p ∈ edgeCandidates (quad xs) l, feasible l p ∧
      ∀ z, feasible l z →
        lexLE (directLoss xs p.1 p.2, p.2) (directLoss xs z.1 z.2, z.2) := by
  let q := quad xs
  have bounds : 0 ≤ q.W ∧ -q.W ≤ q.S ∧ q.S ≤ q.W := quad_weights xs hw
  by_cases zeroW : q.W = 0
  · refine ⟨(0, 0), by simp [edgeCandidates, ← show q = quad xs from rfl, zeroW],
      ⟨le_rfl, hl, le_rfl⟩, ?_⟩
    intro z hz
    exact Or.inr ⟨(loss_of_zero_weight xs hw zeroW _ _).trans
      (loss_of_zero_weight xs hw zeroW _ _).symm, hz.2.2⟩
  have w : 0 < q.W := lt_of_le_of_ne bounds.1 (Ne.symm zeroW)
  obtain ⟨⟨t, h⟩, viable, best⟩ := lex_minimum_exists q w l hl
  have leCost (u v : ℝ) (hz : feasible l (u, v)) :
      polynomial q t h ≤ polynomial q u v :=
    (best _ hz).elim le_of_lt (fun eq => eq.1.le)
  have minHeight : h = bestHeight q t :=
    (height_minimum q w t h viable.2.2).2
      (leCost t (bestHeight q t) ⟨viable.1, viable.2.1, le_max_left _ _⟩)
  let center := (q.P - q.S * h) / q.W
  have tBounds : 0 ≤ clip center l ∧ clip center l ≤ l :=
    ⟨le_min hl (le_max_left _ _), min_le_left _ _⟩
  have minLocation : t = clip center l :=
    (location_minimum q w l h t ⟨viable.1, viable.2.1⟩).2
      (leCost (clip center l) h ⟨tBounds.1, tBounds.2, viable.2.2⟩)
  have members (p : ℝ × ℝ) (hmem :
      p ∈ [(0, max 0 (q.R / q.W)), (l, max 0 ((q.R - q.S * l) / q.W)),
        (clip (q.P / q.W) l, 0)]) : p ∈ edgeCandidates q l := by
    unfold edgeCandidates
    rw [if_neg zeroW]
    exact List.mem_append_left _ hmem
  have hp : (t, h) ∈ edgeCandidates q l := by
    by_cases t0 : t = 0
    · apply members
      simp [minHeight, bestHeight, t0]
    by_cases tl : t = l
    · apply members
      simp [minHeight, bestHeight, tl]
    by_cases h0 : h = 0
    · apply members
      have ht0 : t = clip (q.P / q.W) l := by
        simpa only [center, h0, mul_zero, sub_zero] using minLocation
      rw [ht0, h0]
      simp
    have posT : 0 < t := lt_of_le_of_ne viable.1 (Ne.symm t0)
    have belowT : t < l := lt_of_le_of_ne viable.2.1 tl
    have posH : 0 < h := lt_of_le_of_ne viable.2.2 (Ne.symm h0)
    have eqT : t * q.W = q.P - q.S * h := by
      have hc : t = center := by
        unfold clip at minLocation
        by_cases lo : center ≤ 0
        · rw [max_eq_left lo, min_eq_right hl] at minLocation
          exact (t0 minLocation).elim
        rw [max_eq_right (lt_of_not_ge lo).le] at minLocation
        by_cases hi : l ≤ center
        · rw [min_eq_left hi] at minLocation
          exact (tl minLocation).elim
        · rwa [min_eq_right (lt_of_not_ge hi).le] at minLocation
      rw [hc]
      exact div_mul_cancel₀ _ zeroW
    have eqH : h * q.W = q.R - q.S * t := by
      have hc : h = (q.R - q.S * t) / q.W := by
        unfold bestHeight at minHeight
        by_cases neg : (q.R - q.S * t) / q.W ≤ 0
        · rw [max_eq_left neg] at minHeight
          exact (h0 minHeight).elim
        · rwa [max_eq_right (lt_of_not_ge neg).le] at minHeight
      rw [hc]
      exact div_mul_cancel₀ _ zeroW
    have move_shorter (u v : ℝ) (feasibleAlt : feasible l (u,v))
        (equal : polynomial q u v = polynomial q t h) (shorter : v < h) : False := by
      rcases best _ feasibleAlt with lt | ⟨_, le⟩
      · exact lt_irrefl _ (equal ▸ lt)
      · exact shorter.not_ge le
    have det : 0 < q.W ^ 2 - q.S ^ 2 := by
      have low := bounds.2.1
      have high := bounds.2.2
      have product := mul_nonneg (sub_nonneg.mpr high) (by linarith : 0 ≤ q.W+q.S)
      have nonneg : 0 ≤ q.W ^ 2 - q.S ^ 2 := by nlinarith
      by_contra no
      have eq : q.W ^ 2 - q.S ^ 2 = 0 := le_antisymm (le_of_not_gt no) nonneg
      have factors : (q.W - q.S) * (q.W + q.S) = 0 := by nlinarith only [eq]
      rcases mul_eq_zero.mp factors with plus | minus
      · have same : q.S = q.W := by linarith
        have tc := congrArg (fun x : ℝ => x * t) same
        have hc := congrArg (fun x : ℝ => x * h) same
        have coef : q.P = q.R := by linarith only [eqT, eqH, tc, hc]
        let δ := min (l-t) h
        have positive : 0 < δ := lt_min (sub_pos.mpr belowT) posH
        apply move_shorter (t+δ) (h-δ)
        · exact ⟨by linarith, by linarith [min_le_left (l-t) h], sub_nonneg.mpr (min_le_right _ _)⟩
        · unfold polynomial
          rw [same, coef]
          ring
        · linarith
      · have opposite : q.S = -q.W := by linarith
        have tc := congrArg (fun x : ℝ => x * t) opposite
        have hc := congrArg (fun x : ℝ => x * h) opposite
        have coef : q.P = -q.R := by linarith only [eqT, eqH, tc, hc]
        let δ := min t h
        have positive : 0 < δ := lt_min posT posH
        apply move_shorter (t-δ) (h-δ)
        · exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith, sub_nonneg.mpr (min_le_right _ _)⟩
        · unfold polynomial
          rw [opposite, coef]
          ring
        · linarith
    have solvedT : t = (q.W*q.P - q.S*q.R) / (q.W^2 - q.S^2) := by
      apply (eq_div_iff det.ne').2
      linear_combination q.W * eqT - q.S * eqH
    have solvedH : h = (q.W*q.R - q.S*q.P) / (q.W^2 - q.S^2) := by
      apply (eq_div_iff det.ne').2
      linear_combination q.W * eqH - q.S * eqT
    have pair : (t, h) = ((q.W*q.P - q.S*q.R) / (q.W^2 - q.S^2),
        (q.W*q.R - q.S*q.P) / (q.W^2 - q.S^2)) := Prod.ext solvedT solvedH
    unfold edgeCandidates
    rw [if_neg zeroW]
    dsimp only
    have inside : 0 < q.W^2 - q.S^2 ∧
        feasible l ((q.W*q.P - q.S*q.R) / (q.W^2 - q.S^2),
          (q.W*q.R - q.S*q.P) / (q.W^2 - q.S^2)) := ⟨det, pair ▸ viable⟩
    rw [if_pos inside]
    exact List.mem_append_right _ (List.mem_singleton.mpr pair)
  refine ⟨(t,h), hp, viable, ?_⟩
  intro z hz
  simpa only [loss_polynomial] using best z hz

structure Candidate where
  taxon : ℕ
  residual : ℝ
  height : ℝ

def pick (prior : Option Candidate) (x : Candidate) : Option Candidate :=
  match prior with
  | none => some x
  | some y =>
    if x.height < y.height ∨ (x.height = y.height ∧ x.taxon < y.taxon) then some x else prior

def winner (byResidual : List Candidate) (best eta : ℝ) : Option Candidate :=
  (byResidual.takeWhile fun x => decide (x.residual ≤ best + eta)).foldl pick none

private def candidateLE (x y : Candidate) : Prop :=
  x.height < y.height ∨ (x.height = y.height ∧ x.taxon ≤ y.taxon)

private theorem candidate_le_trans {x y z : Candidate}
    (xy : candidateLE x y) (yz : candidateLE y z) : candidateLE x z := by
  rcases xy with lt | ⟨eq, hxy⟩ <;> rcases yz with lt' | ⟨eq', hyz⟩
  · exact Or.inl (lt.trans lt')
  · exact Or.inl (lt.trans_le eq'.le)
  · exact Or.inl (eq.le.trans_lt lt')
  · exact Or.inr ⟨eq.trans eq', hxy.trans hyz⟩

private theorem fold_pick (xs : List Candidate) (seed : Candidate) :
    ∃ best, xs.foldl pick (some seed) = some best ∧ best ∈ seed :: xs ∧
      ∀ y ∈ seed :: xs, candidateLE best y := by
  induction xs generalizing seed with
  | nil =>
    exact ⟨seed, rfl, by simp, fun y hy => by
      obtain rfl := List.mem_singleton.mp hy
      exact Or.inr ⟨rfl, le_rfl⟩⟩
  | cons x xs ih =>
    change ∃ best, xs.foldl pick (pick (some seed) x) = some best ∧ _
    have picked : pick (some seed) x =
        if x.height < seed.height ∨ (x.height = seed.height ∧ x.taxon < seed.taxon)
        then some x else some seed := rfl
    rw [picked]
    split
    · rename_i preferred
      have hs : candidateLE x seed :=
        preferred.imp id (fun ⟨h, k⟩ => ⟨h, k.le⟩)
      obtain ⟨best, eq, mem, minimal⟩ := ih x
      refine ⟨best, eq, List.mem_cons_of_mem _ mem, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact candidate_le_trans (minimal x List.mem_cons_self) hs
      · exact minimal y hy
    · rename_i preferred
      have hx : candidateLE seed x := by
        unfold candidateLE
        rcases lt_trichotomy seed.height x.height with lt | eq | gt
        · exact Or.inl lt
        · exact Or.inr ⟨eq, Nat.le_of_not_gt (fun lt => preferred (Or.inr ⟨eq.symm, lt⟩))⟩
        · exact (preferred (Or.inl gt)).elim
      obtain ⟨best, eq, mem, minimal⟩ := ih seed
      refine ⟨best, eq, ?_, ?_⟩
      · rcases List.mem_cons.mp mem with eq' | rest
        · exact List.mem_cons.mpr (.inl eq')
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)
      · intro y hy
        rcases List.mem_cons.mp hy with eq' | step
        · exact minimal y (List.mem_cons.mpr (.inl eq'))
        · rcases List.mem_cons.mp step with eq' | step'
          · subst y
            exact candidate_le_trans (minimal seed List.mem_cons_self) hx
          · exact minimal y (List.mem_cons_of_mem _ step')

private theorem sorted_prefix (xs : List Candidate) (bound : ℝ)
    (sorted : xs.Pairwise (fun x y => x.residual ≤ y.residual)) (x : Candidate) :
    x ∈ xs.takeWhile (fun y => decide (y.residual ≤ bound)) ↔ x ∈ xs ∧ x.residual ≤ bound := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases ok : y.residual ≤ bound
    · simp only [List.takeWhile_cons, ok, decide_true, if_true, List.mem_cons, ih tail]
      constructor
      · rintro (rfl | ⟨mem, h⟩)
        · exact ⟨Or.inl rfl, ok⟩
        · exact ⟨Or.inr mem, h⟩
      · rintro ⟨rfl | mem, h⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨mem, h⟩
    · simp only [List.takeWhile_cons, ok, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
        false_iff, List.mem_cons]
      rintro ⟨rfl | mem, h⟩
      · exact ok h
      · exact ok ((head x mem).trans h)

theorem tolerance_path_correct (candidates : List Candidate)
    (sorted : candidates.Pairwise (fun x y => x.residual ≤ y.residual))
    (qstar eta : ℝ) (heta : 0 ≤ eta)
    (minimum : (∃ x ∈ candidates, x.residual = qstar) ∧
      ∀ x ∈ candidates, qstar ≤ x.residual) :
    ∃ selected, winner candidates qstar eta = some selected ∧
      selected ∈ candidates ∧ selected.residual ≤ qstar + eta ∧
      ∀ x ∈ candidates, x.residual ≤ qstar + eta →
        selected.height < x.height ∨
          (selected.height = x.height ∧ selected.taxon ≤ x.taxon) := by
  let eligible := candidates.takeWhile fun x => decide (x.residual ≤ qstar + eta)
  obtain ⟨someMin, mem, least⟩ := minimum.1
  have inPrefix : someMin ∈ eligible :=
    (sorted_prefix candidates (qstar + eta) sorted someMin).2 ⟨mem, by linarith⟩
  cases h : eligible with
  | nil => simp [h] at inPrefix
  | cons head rest =>
    obtain ⟨best, folded, hi, better⟩ := fold_pick rest head
    have eligibleBest : best ∈ eligible := h ▸ hi
    obtain ⟨bestMem, bestResidual⟩ :=
      (sorted_prefix candidates (qstar + eta) sorted best).1 eligibleBest
    refine ⟨best, ?_, bestMem, bestResidual, ?_⟩
    · unfold winner
      change eligible.foldl pick none = some best
      rw [h]
      exact folded
    · intro x mem bound
      have inside : x ∈ eligible :=
        (sorted_prefix candidates (qstar + eta) sorted x).2 ⟨mem, bound⟩
      exact better x (by simpa [h] using inside)

theorem tolerance_changes_only_at_gaps (candidates : List Candidate) (best a b : ℝ)
    (hab : a ≤ b)
    (noEntry : ∀ x ∈ candidates, ¬ (a < x.residual - best ∧ x.residual - best ≤ b)) :
    winner candidates best a = winner candidates best b := by
  have same : ∀ x ∈ candidates, x.residual ≤ best + a ↔ x.residual ≤ best + b := by
    intro x mem
    refine ⟨fun h => h.trans (add_le_add_right hab best), ?_⟩
    intro h
    by_contra failed
    exact noEntry x mem ⟨by linarith, by linarith⟩
  have take : candidates.takeWhile (fun x => decide (x.residual ≤ best + a)) =
      candidates.takeWhile (fun x => decide (x.residual ≤ best + b)) := by
    induction candidates with
    | nil => rfl
    | cons x xs ih =>
      have head := same x List.mem_cons_self
      have tail := ih (fun y mem => noEntry y (List.mem_cons_of_mem _ mem))
        (fun y mem => same y (List.mem_cons_of_mem _ mem))
      simp [List.takeWhile_cons, head, tail]
  unfold winner
  rw [take]

def bestLocation (q : Quad) (l h : ℝ) : ℝ := clip ((q.P - q.S * h) / q.W) l

def profiled (q : Quad) (l h : ℝ) : ℝ := polynomial q (bestLocation q l h) h

private theorem clip_in_interval (x l : ℝ) (hl : 0 ≤ l) :
    0 ≤ clip x l ∧ clip x l ≤ l :=
  ⟨le_min hl (le_max_left _ _), min_le_left _ _⟩

private theorem minimum_location (q : Quad) (w : 0 < q.W) (l h t : ℝ)
    (hl : 0 ≤ l) (ht : 0 ≤ t ∧ t ≤ l) :
    0 ≤ bestLocation q l h ∧ bestLocation q l h ≤ l ∧
      profiled q l h ≤ polynomial q t h := by
  have bounds := clip_in_interval ((q.P - q.S * h) / q.W) l hl
  exact ⟨bounds.1, bounds.2, (location_minimum q w l h t ht).1⟩

theorem budget_profile_at_height (xs : List Observation) (q : Quad) (hq : q = quad xs)
    (hw : ∀ a ∈ xs, 0 ≤ a.weight) (weight : 0 < q.W)
    (l h : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ l) :
    0 ≤ bestLocation q l h ∧ bestLocation q l h ≤ l ∧
      profiled q l h ≤ polynomial q t h := by
  exact minimum_location q weight l h t hl ht

private theorem loss_convex (xs : List Observation) (hw : ∀ a ∈ xs, 0 ≤ a.weight)
    (t₁ a t₂ b s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    directLoss xs (s * t₁ + (1 - s) * t₂) (s * a + (1 - s) * b) ≤
      s * directLoss xs t₁ a + (1 - s) * directLoss xs t₂ b := by
  induction xs with
  | nil => simp [directLoss]
  | cons head tail ih =>
    have rest := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have nonneg := mul_nonneg (hw head List.mem_cons_self)
      (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
        (sq_nonneg ((head.residual - sign head * t₁ - a) - (head.residual - sign head * t₂ - b))))
    simp only [directLoss, List.map_cons, List.sum_cons] at rest ⊢
    linear_combination rest + nonneg

theorem budget_profile_convex (xs : List Observation) (q : Quad) (hq : q = quad xs)
    (hw : ∀ a ∈ xs, 0 ≤ a.weight) (weight : 0 < q.W)
    (l a b s : ℝ) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    profiled q l (s * a + (1 - s) * b) ≤
      s * profiled q l a + (1 - s) * profiled q l b := by
  subst q
  let q := quad xs
  let ta := bestLocation q l a
  let tb := bestLocation q l b
  have ba := clip_in_interval ((q.P - q.S * a) / q.W) l hl
  have bb := clip_in_interval ((q.P - q.S * b) / q.W) l hl
  have bound : 0 ≤ s * ta + (1 - s) * tb ∧ s * ta + (1 - s) * tb ≤ l := by
    change 0 ≤ ta ∧ ta ≤ l at ba
    change 0 ≤ tb ∧ tb ≤ l at bb
    exact ⟨add_nonneg (mul_nonneg hs.1 ba.1) (mul_nonneg (sub_nonneg.mpr hs.2) bb.1),
      by nlinarith [mul_le_mul_of_nonneg_left ba.2 hs.1, mul_le_mul_of_nonneg_left bb.2 (sub_nonneg.mpr hs.2)]⟩
  refine (minimum_location q weight l _ _ hl bound).2.2.trans ?_
  change polynomial q (s * ta + (1 - s) * tb) (s * a + (1 - s) * b) ≤
    s * polynomial q ta a + (1 - s) * polynomial q tb b
  dsimp [q]
  simp only [← loss_polynomial]
  exact loss_convex xs hw ta a tb b s hs

structure SpanProjection (T O : Type) where
  distance : T → T → ℝ
  leaf : O → T
  project : T → T
  fixed : ∀ p, project (project p) = project p
  nonnegative : ∀ p q, 0 ≤ distance p q
  gate : ∀ p i, distance p (leaf i) =
    distance p (project p) + distance (project p) (leaf i)
  separates : ∀ p q, project p = p → project q = q →
    (∃ c : ℝ, ∀ i, distance p (leaf i) = distance q (leaf i) + c) → p = q

def zeroFit {T O : Type} (Tproj : SpanProjection T O) (p q : T) (h g : ℝ) : Prop :=
  ∀ i, Tproj.distance q (Tproj.leaf i) + g = Tproj.distance p (Tproj.leaf i) + h

theorem zero_residual_fiber {T O : Type} [Nonempty O] (Tproj : SpanProjection T O)
    (p q : T) (h g : ℝ) (hg : 0 ≤ g) :
    let z := Tproj.project p
    let H := h + Tproj.distance p z
    zeroFit Tproj p q h g ↔ Tproj.project q = z ∧
      Tproj.distance q z ≤ H ∧ g = H - Tproj.distance q z := by
  dsimp
  constructor
  · intro exactFit
    have projects : Tproj.project q = Tproj.project p := by
      apply Tproj.separates _ _ (Tproj.fixed q) (Tproj.fixed p)
      refine ⟨h + Tproj.distance p (Tproj.project p) - g -
        Tproj.distance q (Tproj.project q), ?_⟩
      intro i
      have fit := exactFit i
      rw [Tproj.gate q i, Tproj.gate p i] at fit
      linarith
    have pendant : g = h + Tproj.distance p (Tproj.project p) -
        Tproj.distance q (Tproj.project p) := by
      obtain ⟨i⟩ := ‹Nonempty O›
      have fit := exactFit i
      rw [Tproj.gate q i, Tproj.gate p i, projects] at fit
      linarith
    exact ⟨projects, by linarith, pendant⟩
  · rintro ⟨projects, _, pendant⟩ i
    rw [Tproj.gate q i, Tproj.gate p i, projects]
    linarith

theorem shortest_pendant {T O : Type} [Nonempty O] (Tproj : SpanProjection T O)
    (p : T) (h R : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ R)
    (maximum : ∀ q, Tproj.project q = Tproj.project p →
      Tproj.distance q (Tproj.project p) ≤ R)
    (radial : ∀ r, 0 ≤ r → r ≤ R →
      ∃ q, Tproj.project q = Tproj.project p ∧ Tproj.distance q (Tproj.project p) = r) :
    let H := h + Tproj.distance p (Tproj.project p)
    let g := max 0 (H - R)
    (∃ q, zeroFit Tproj p q h g) ∧
      ∀ q v, 0 ≤ v → zeroFit Tproj p q h v → g ≤ v := by
  let z := Tproj.project p
  let H := h + Tproj.distance p z
  have hH : 0 ≤ H := add_nonneg hh (Tproj.nonnegative p z)
  have hm : 0 ≤ min R H := le_min hr hH
  have algebra : max 0 (H - R) = H - min R H := by
    by_cases h : R ≤ H
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
    · have h' : H ≤ R := (lt_of_not_ge h).le
      rw [max_eq_left (sub_nonpos.mpr h'), min_eq_right h', sub_self]
  obtain ⟨q, qz, qr⟩ := radial (min R H) hm (min_le_left _ _)
  change (∃ q, zeroFit Tproj p q h (max 0 (H - R))) ∧ _
  constructor
  · refine ⟨q, (zero_residual_fiber Tproj p q h _ (le_max_left _ _)).2 ?_⟩
    change Tproj.project q = z ∧ Tproj.distance q z ≤ H ∧ max 0 (H - R) = H - Tproj.distance q z
    exact ⟨qz, qr ▸ min_le_right R H, qr ▸ algebra⟩
  · intro q v hv hf
    obtain ⟨qz, _, eq⟩ := (zero_residual_fiber Tproj p q h v hv).1 hf
    exact max_le hv (by linarith [maximum q qz])

end

end PendantToleranceChallenge
