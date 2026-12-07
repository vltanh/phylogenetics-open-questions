module

public import ArcCertified.Defs

set_option autoImplicit false

@[expose] public section

namespace ArcCertified

open scoped BigOperators

private theorem positive_product (scale : ℕ) (ratios : List ℝ)
    (hn : ∀ r ∈ ratios, 0 < r) : 0 < (ratios.map (fun r => r^scale)).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact pow_pos (hn r hr) _

private theorem log_power_product (scale : ℕ) (ratios : List ℝ)
    (hn : ∀ r ∈ ratios, 0 < r) :
    Real.log ((ratios.map (fun r => r^scale)).prod) =
      (scale : ℝ) * (ratios.map Real.log).sum := by
  induction ratios with
  | nil => simp
  | cons r xs ih =>
      have hp := hn r (by simp)
      have hs : ∀ b ∈ xs, 0 < b := fun b hb => hn b (by simp [hb])
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [Real.log_mul (pow_pos hp scale).ne' (positive_product scale xs hs).ne',
        Real.log_pow, ih hs, mul_add]

private theorem log_sum_div (c : ℝ) (ratios : List ℝ) :
    (ratios.map (fun r => Real.log r / c)).sum = (ratios.map Real.log).sum / c := by
  induction ratios with
  | nil => simp
  | cons r xs ih => simp [ih, add_div]

private theorem factor_positive (scale : ℕ) (u : ℤ) (ratios : List ℝ)
    (hn : ∀ r ∈ ratios, 0 < r) : 0 < pairFactor scale u ratios :=
  mul_pos (zpow_pos (by norm_num) _) (positive_product scale ratios hn)

private theorem log_factor_score (scale : ℕ) (hs : 0 < scale) (u : ℤ) (ratios : List ℝ)
    (hn : ∀ r ∈ ratios, 0 < r) :
    Real.log (pairFactor scale u ratios) =
      ((scale : ℝ) * Real.log 2) * pairLogScore scale u ratios := by
  unfold pairFactor pairLogScore
  rw [Real.log_mul (zpow_pos (by norm_num) _).ne' (positive_product scale ratios hn).ne',
    Real.log_zpow, log_power_product scale ratios hn, log_sum_div]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : (scale : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp [hlog.ne',hscale]

/-- Positive exact factors order PMcomp log-scores, including ties. -/
theorem pairScoreOrder (scale : ℕ) (hscale : 0 < scale) (u v : ℤ)
    (ratios more : List ℝ) (hpos : ∀ r ∈ ratios, 0 < r) (hmore : ∀ r ∈ more, 0 < r) :
    pairLogScore scale u ratios ≤ pairLogScore scale v more ↔
      pairFactor scale u ratios ≤ pairFactor scale v more := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : 0 < (scale : ℝ) := by exact_mod_cast hscale
  rw [← Real.log_le_log_iff (factor_positive scale u ratios hpos) (factor_positive scale v more hmore),
    log_factor_score scale hscale u ratios hpos, log_factor_score scale hscale v more hmore]
  exact (mul_le_mul_iff_right₀ (mul_pos hcast hl)).symm

/-- The endpoint relaxation charges half the weight of every partial arc. -/
theorem halfEndpointIdentity {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) :
    endpoints arcs selected / 2 - intact arcs selected = singlyRetained arcs selected / 2 := by
  unfold endpoints intact singlyRetained
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hf : (arcs a).first ∈ selected <;> by_cases hl : (arcs a).last ∈ selected <;>
    norm_num [present,hf,hl]

/-- The optimistic whole-path score yields the exact gap at its maximizer. -/
theorem optimisticBracket {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (bonus : ℝ) (hbonus : 0 ≤ bonus) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (_hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base bonus H ≤ optimism arcs base bonus winner) :
    hybrid arcs base bonus winner =
      optimism arcs base bonus winner - bonus * singlyRetained arcs (retained winner) / 2 ∧
    (∀ H ∈ feasible, hybrid arcs base bonus H ≤ optimism arcs base bonus winner) ∧
    optimism arcs base bonus winner - hybrid arcs base bonus winner ≤ bonus * totalWeight arcs / 2 := by
  have hpoint (path : Path) : hybrid arcs base bonus path =
      optimism arcs base bonus path - bonus * singlyRetained arcs (retained path) / 2 := by
    have h := halfEndpointIdentity arcs (retained path)
    unfold hybrid optimism
    nlinarith
  have hnonneg (path : Path) : 0 ≤ singlyRetained arcs (retained path) := by
    unfold singlyRetained
    exact Finset.sum_nonneg (fun a _ => by split <;> first | exact hweights a | rfl)
  have hupper (path : Path) : singlyRetained arcs (retained path) ≤ totalWeight arcs := by
    unfold singlyRetained totalWeight
    exact Finset.sum_le_sum (fun a _ => by split <;> first | rfl | exact hweights a)
  refine ⟨hpoint winner,?_,?_⟩
  · intro H hH
    rw [hpoint]
    exact (sub_le_self _ (div_nonneg (mul_nonneg hbonus (hnonneg H)) (by norm_num))).trans (hmax H hH)
  · rw [hpoint]
    linarith [mul_le_mul_of_nonneg_left (hupper winner) hbonus]

/-- An endpoint-optimal path with no broken arc is an intact-arc optimum. -/
theorem exactWhenNoPartial {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (bonus : ℝ) (hbonus : 0 ≤ bonus) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base bonus H ≤ optimism arcs base bonus winner)
    (hpartial : singlyRetained arcs (retained winner) = 0) :
    ∀ H ∈ feasible, hybrid arcs base bonus H ≤ hybrid arcs base bonus winner := by
  obtain ⟨hEq,hUpper,_⟩ := optimisticBracket arcs base bonus hbonus hweights feasible winner hwin hmax
  rw [hpartial, mul_zero, zero_div, sub_zero] at hEq
  simpa [← hEq] using hUpper

private theorem advance_left_ge (start : Cell) (m : Move) :
    start.1 ≤ (advance start m).1 := by cases m <;> simp [advance]

private theorem finish_left_ge (start : Cell) (path : Path) :
    start.1 ≤ (finish start path).1 := by
  induction path generalizing start with
  | nil => rfl
  | cons m rest ih =>
      exact (advance_left_ge start m).trans (ih (advance start m))

private theorem hits_left_bounds (start : Cell) (path : Path) (cell : Cell)
    (hm : cell ∈ hits start path) : start.1 < cell.1 ∧ cell.1 ≤ (finish start path).1 := by
  induction path generalizing start with
  | nil => simp [hits] at hm
  | cons m rest ih =>
      have hstep (hm' : cell ∈ hits (advance start m) rest) :
          start.1 < cell.1 ∧ cell.1 ≤ (finish start (m :: rest)).1 := by
        have hh := ih (advance start m) hm'
        exact ⟨(advance_left_ge start m).trans_lt hh.1,hh.2⟩
      cases m with
      | left => exact hstep hm
      | right => exact hstep hm
      | diagonal =>
          change cell ∈ insert (advance start .diagonal) (hits (advance start .diagonal) rest) at hm
          rcases Finset.mem_insert.mp hm with rfl | hh
          · exact ⟨Nat.lt_succ_self _, finish_left_ge _ _⟩
          · exact hstep hh

private theorem hits_append (start : Cell) (initial suffix : Path) :
    hits start (initial ++ suffix) = hits start initial ∪ hits (finish start initial) suffix := by
  induction initial generalizing start with
  | nil => simp [hits,finish]
  | cons m rest ih =>
      cases m <;> simp [hits, finish, ih, Finset.insert_union]

private theorem base_append (score : TransitionScore) (start : Cell) (prev : Option Move)
    (initial suffix : Path) :
    pathBaseFrom score start prev (initial ++ suffix) =
      pathBaseFrom score start prev initial +
        pathBaseFrom score (finish start initial) (initial.getLast?.or prev) suffix := by
  induction initial generalizing start prev with
  | nil => simp [pathBaseFrom,finish]
  | cons m rest ih =>
      have hlast : ((m :: rest).getLast?).or prev = rest.getLast?.or (some m) := by
        cases rest with
        | nil => simp
        | cons head tail =>
            rw [List.getLast?_cons_cons]
            cases he : (head :: tail).getLast? with
            | none => simp at he
            | some x => simp
      simp [pathBaseFrom, finish, ih, hlast, add_assoc]

/-- The saved live mask controls the additional intact reward of every suffix. -/
theorem sameLiveContinuation {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (initial other suffix : Path)
    (hposition : finish (0, 0) initial = finish (0, 0) other)
    (hmask : liveSignature arcs initial = liveSignature arcs other) :
    intact arcs (retained (initial ++ suffix)) - intact arcs (retained initial) =
      intact arcs (retained (other ++ suffix)) - intact arcs (retained other) := by
  classical
  unfold intact retained
  rw [hits_append, hits_append, hposition, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let a := arcs k
  let l := hits (0,0) initial
  let r := hits (0,0) other
  let rest := hits (finish (0,0) other) suffix
  let cut := (finish (0,0) other).1
  change a.weight * present (l ∪ rest) a.first * present (l ∪ rest) a.last -
      a.weight * present l a.first * present l a.last =
    a.weight * present (r ∪ rest) a.first * present (r ∪ rest) a.last -
      a.weight * present r a.first * present r a.last
  have hord : a.first.1 < a.last.1 := (horder k).1
  have hprefix (c : Cell) (hc : cut < c.1) : c ∉ l ∧ c ∉ r := by
    constructor
    · intro h
      have hh := (hits_left_bounds (0,0) initial c h).2
      rw [hposition] at hh
      exact (not_le_of_gt hc) hh
    · exact fun h => (not_le_of_gt hc) (hits_left_bounds (0,0) other c h).2
  have hsuffix (c : Cell) (hc : c.1 ≤ cut) : c ∉ rest := by
    exact fun h => (not_lt_of_ge hc) (hits_left_bounds (finish (0,0) other) suffix c h).1
  by_cases hBack : a.last.1 ≤ cut
  · have hs1 := hsuffix a.first (hord.le.trans hBack)
    have hs2 := hsuffix a.last hBack
    simp [present,Finset.mem_union,hs1,hs2]
  have hFront := hprefix a.last (lt_of_not_ge hBack)
  by_cases hFirst : cut < a.first.1
  · have hpre := hprefix a.first hFirst
    simp [present,Finset.mem_union,hFront.1,hFront.2,hpre.1,hpre.2]
  have hs := hsuffix a.first (le_of_not_gt hFirst)
  have hlive : live a cut := ⟨le_of_not_gt hFirst,lt_of_not_ge hBack⟩
  have hlive' : live (arcs k) (finish (0,0) initial).1 := by
    rw [hposition]
    exact hlive
  have hmem : a.first ∈ l ↔ a.first ∈ r := by
    calc
      _ ↔ k ∈ liveSignature arcs initial := by
        rw [liveSignature, Finset.mem_filter]
        simp [hlive',retained,a,l]
      _ ↔ k ∈ liveSignature arcs other := by rw [hmask]
      _ ↔ _ := by
        rw [liveSignature, Finset.mem_filter]
        have h : live (arcs k) (finish (0,0) other).1 := hlive
        simp [h,retained,a,r]
  simp [present,Finset.mem_union,hs,hFront.1,hFront.2,hmem]

/-- The finite-state merge can discard the lower scored initial in any common state. -/
theorem discardLesserPrefix {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (score : TransitionScore) (bonus : ℝ)
    (initial other suffix : Path)
    (hposition : finish (0, 0) initial = finish (0, 0) other)
    (hlast : initial.getLast? = other.getLast?)
    (hmask : liveSignature arcs initial = liveSignature arcs other)
    (hscore : hybrid arcs (baseFromGrid score) bonus other ≤ hybrid arcs (baseFromGrid score) bonus initial) :
    hybrid arcs (baseFromGrid score) bonus (other ++ suffix) ≤
      hybrid arcs (baseFromGrid score) bonus (initial ++ suffix) := by
  have hIntact := sameLiveContinuation arcs horder initial other suffix hposition hmask
  have hscaled := congrArg (fun value => bonus * value) hIntact
  have hbase (p : Path) : baseFromGrid score (p ++ suffix) =
      baseFromGrid score p + pathBaseFrom score (finish (0,0) p) p.getLast? suffix := by
    simpa [baseFromGrid] using base_append score (0,0) none p suffix
  unfold hybrid at hscore ⊢
  rw [hbase other, hbase initial, hposition, hlast]
  nlinarith

end ArcCertified
