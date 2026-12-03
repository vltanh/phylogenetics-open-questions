module
public import FastFlank.LengthLaws
import all FastFlank.LengthLaws
/-! Word stationarity of the finite-edge kernel. -/

public noncomputable section
namespace FastFlank
open scoped BigOperators Classical

private theorem letterMass_cons {A : Type} (p : Parameters A) (a : A) (w : Word A) :
    letterMass p (a::w) = p.pi a * letterMass p w := rfl

private theorem stationary_cons {A : Type} (p : Parameters A) (a : A) (w : Word A) :
    stationary p (a::w) = rho p * p.pi a * stationary p w := by
  simp only [stationary, List.length_cons, pow_succ, letterMass_cons]
  ring

private theorem letterMass_split {A : Type} (p : Parameters A) (w : Word A) (j : ℕ) :
    letterMass p (w.take j) * letterMass p (w.drop j) = letterMass p w := by
  unfold letterMass
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

private theorem mortalConvolution_row_sum {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    HasSum (mortalConvolution p s x) 1 := by
  have law := mortalConvolution_pgf p hp s 1 hs (by norm_num) x
  have g1 := (pgf_ones p hp s hs).2
  simpa [g1] using law

private def averagedMortal {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (s : ℝ) (w : Word A) := ∑ a, p.pi a * mortalBlock p s a w

private theorem averagedMortal_nil {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) :
    averagedMortal p s [] = emptyBlock p s := by
  simp [averagedMortal, mortalBlock, ← Finset.sum_mul, hp.2.2.2.1]

private theorem averagedMortal_cons {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (b : A) (rest : Word A) :
    let d := emptyBlock p s
    let beta := rho p * d
    averagedMortal p s (b::rest) =
      (1-beta)*beta^rest.length*(1-d)*letterMass p (b::rest) := by
  let d := emptyBlock p s
  let beta := rho p * d
  let survival := Real.exp (-p.death*s)
  let rep := 1-survival-d
  let coef := (1-beta)*beta^rest.length*letterMass p rest
  have terms (a : A) : p.pi a * mortalBlock p s a (b::rest) =
      coef*(survival*(p.pi a*subst p s a b) + (rep*p.pi b)*p.pi a) := by
    simp only [mortalBlock, coef, beta, d, survival, rep]
    ring
  unfold averagedMortal
  simp_rw [terms]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    subst_stationary p hp s b, hp.2.2.2.1, mul_one]
  simp only [coef, rep, letterMass_cons]
  ring

private def mortalEquilibrium {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A) (s : ℝ)
    (y : Word A) := ∑' x, stationary p x * mortalConvolution p s x y

private theorem mortalEquilibrium_summable {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (y : Word A) :
    Summable (fun x => stationary p x * mortalConvolution p s x y) := by
  apply Summable.of_nonneg_of_le _ _ (stationary_word_hasSum p hp).summable
  · intro x
    exact mul_nonneg (stationary_nonneg p hp x) (mortalConvolution_nonneg p hp s hs x y)
  · intro x
    have member := mortalConvolution_row_sum p hp s hs x
    have bound : mortalConvolution p s x y ≤ 1 := by
      rw [← member.tsum_eq]
      exact member.summable.le_tsum y (fun z _ => mortalConvolution_nonneg p hp s hs x z)
    exact mul_le_of_le_one_right (stationary_nonneg p hp x) bound

/-- Conditioning on the first root letter gives a renewal equation for the
equilibrium average of the mortal-descendant convolution. -/
private theorem mortalEquilibrium_renewal {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (y : Word A) :
    mortalEquilibrium p s y = (1-rho p)*(if y=[] then 1 else 0) +
      rho p * ∑ j ∈ Finset.range (y.length+1), averagedMortal p s (y.take j) *
        mortalEquilibrium p s (y.drop j) := by
  let term (x : Word A) := stationary p x * mortalConvolution p s x y
  let E := wordHeadEquiv A
  have h : Summable term := mortalEquilibrium_summable p hp s hs y
  have split : Summable (term ∘ E) := E.summable_iff.mpr h
  have splitL : Summable ((term ∘ E) ∘ Sum.inl) :=
    split.comp_injective Sum.inl_injective
  have splitR : Summable ((term ∘ E) ∘ Sum.inr) :=
    split.comp_injective Sum.inr_injective
  have partition : mortalEquilibrium p s y = term [] + ∑' z : A × Word A, term (z.1::z.2) := by
    unfold mortalEquilibrium
    change (∑' x, term x) = _
    rw [← E.tsum_eq]
    change (∑' z, (term ∘ E) z) = _
    rw [Summable.tsum_sum splitL splitR, tsum_fintype]
    simp [E, wordHeadEquiv, Function.comp_def]
  have rootOne (a : A) :
      (∑' x : Word A, term (a::x)) =
      ∑ j ∈ Finset.range (y.length+1), (rho p*p.pi a*mortalBlock p s a (y.take j)) *
        mortalEquilibrium p s (y.drop j) := by
    have summableTerm (j : ℕ) (hj : j ∈ Finset.range (y.length+1)) :
        Summable (fun x : Word A => (rho p*p.pi a*mortalBlock p s a (y.take j)) *
          (stationary p x * mortalConvolution p s x (y.drop j))) :=
      (mortalEquilibrium_summable p hp s hs (y.drop j)).mul_left _
    have eq (x : Word A) :
        term (a::x) = ∑ j ∈ Finset.range (y.length+1), (rho p*p.pi a*mortalBlock p s a (y.take j)) *
          (stationary p x * mortalConvolution p s x (y.drop j)) := by
      simp only [term, stationary_cons, mortalConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [eq, Summable.tsum_finsetSum summableTerm, tsum_mul_left, mortalEquilibrium]
  have prodSummable : Summable (fun z : A × Word A => term (z.1::z.2)) := splitR
  rw [partition, prodSummable.tsum_prod, tsum_fintype]
  simp_rw [rootOne]
  have empty : term [] = (1-rho p)*(if y=[] then 1 else 0) := by
    by_cases e : y=[] <;> simp [term, stationary, letterMass, mortalConvolution, e]
  rw [empty]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [averagedMortal, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

private def geometricRemainder (r beta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (r-beta)*r^n

private theorem geometric_convolution (r beta : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), beta^j * geometricRemainder r beta (m-j)) = r^m := by
  induction m with
  | zero => simp [geometricRemainder]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have shape (j : ℕ) : beta^(j+1)*geometricRemainder r beta (m+1-(j+1)) =
        beta * (beta^j * geometricRemainder r beta (m-j)) := by
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    simp_rw [shape, ← Finset.mul_sum, ih]
    simp only [pow_zero, Nat.sub_zero, one_mul, geometricRemainder, pow_succ]
    ring

private theorem mortalEquilibrium_formula {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (w : Word A) :
    let beta := rho p * emptyBlock p s
    mortalEquilibrium p s w =
      ((1-rho p)/(1-beta)) * geometricRemainder (rho p) beta w.length * letterMass p w := by
  let r := rho p
  let d := emptyBlock p s
  let beta := r*d
  let C := (1-r)/(1-beta)
  have den : 0 < 1-beta := sub_pos.mpr (beta_range p hp s hs).2
  have remove : C * (1-beta) = 1-r := div_mul_cancel₀ _ den.ne'
  change mortalEquilibrium p s w = C * geometricRemainder r beta w.length * letterMass p w
  suffices each : ∀ (n : ℕ) (y : Word A), y.length = n →
      mortalEquilibrium p s y = C * geometricRemainder r beta y.length * letterMass p y by
    exact each _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    have eq := mortalEquilibrium_renewal p hp s hs y
    change mortalEquilibrium p s y = (1-r)*(if y=[] then 1 else 0) +
      r * ∑ j ∈ Finset.range (y.length+1), averagedMortal p s (y.take j) * mortalEquilibrium p s (y.drop j) at eq
    rw [Finset.sum_range_succ'] at eq
    simp only [List.take_zero, List.drop_zero, averagedMortal_nil p hp s] at eq
    have split : (1-beta) * mortalEquilibrium p s y =
        (1-r)*(if y=[] then 1 else 0) +
          r * ∑ j ∈ Finset.range y.length, averagedMortal p s (y.take (j+1)) * mortalEquilibrium p s (y.drop (j+1)) := by
      change (1-r*d)*mortalEquilibrium p s y = _
      linarith
    apply (mul_left_cancel₀ den.ne')
    rw [split]
    cases y with
    | nil =>
      simp [geometricRemainder, letterMass]
      linarith
    | cons b rest =>
      have hy' : n = rest.length+1 := hy.symm
      have constant : r * ((1-beta)*(1-d)) = (1-beta)*(r-beta) := by dsimp [beta]; ring
      have reduce j (present : j ∈ Finset.range (b::rest).length) :
          r * (averagedMortal p s ((b::rest).take (j+1))*mortalEquilibrium p s ((b::rest).drop (j+1))) =
            ((1-beta)*(r-beta)*C*letterMass p (b::rest)) *
              (beta^j * geometricRemainder r beta (rest.length-j)) := by
        have jBound : j ≤ rest.length := by
          have := Finset.mem_range.mp present
          simp only [List.length_cons] at this
          omega
        have shorter : ((b::rest).drop (j+1)).length < n := by
          rw [List.length_drop, hy]
          omega
        have term := ih _ shorter ((b::rest).drop (j+1)) rfl
        rw [term, List.take_succ_cons, averagedMortal_cons p hp s b, List.length_take,
          min_eq_left jBound]
        have len : ((b::rest).drop (j+1)).length = rest.length-j := by simp
        rw [len]
        have letters : letterMass p (b::rest.take j) * letterMass p ((b::rest).drop (j+1)) =
            letterMass p (b::rest) := by
          simpa only [List.take_succ_cons] using letterMass_split p (b::rest) (j+1)
        change r * (((1-beta)*beta^j*(1-d)*letterMass p (b::rest.take j)) *
                (C * geometricRemainder r beta (rest.length-j) * letterMass p ((b::rest).drop (j+1)))) = _
        calc
          _ = (r * ((1-beta)*(1-d))) * C *
              (letterMass p (b::rest.take j) * letterMass p ((b::rest).drop (j+1))) *
              (beta^j * geometricRemainder r beta (rest.length-j)) := by ring
          _ = _ := by rw [constant, letters]
      simp only [List.cons_ne_nil, ite_false, mul_zero, zero_add]
      rw [Finset.mul_sum]
      have reindexed : (∑ j ∈ Finset.range (b::rest).length,
          r * (averagedMortal p s ((b::rest).take (j+1))*mortalEquilibrium p s ((b::rest).drop (j+1)))) =
          ((1-beta)*(r-beta)*C*letterMass p (b::rest)) *
            ∑ j ∈ Finset.range (rest.length+1), beta^j * geometricRemainder r beta (rest.length-j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl reduce
      rw [reindexed, geometric_convolution]
      simp only [List.length_cons, geometricRemainder]
      ring

theorem edge_stationary_word {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (y : Word A) :
    ∑' x, stationary p x * edge p s x y = stationary p y := by
  let r := rho p
  let beta := r*emptyBlock p s
  let C := (1-r)/(1-beta)
  have den : 0 < 1-beta := sub_pos.mpr (beta_range p hp s hs).2
  have remove : (1-beta)*C = 1-r := by rw [mul_comm]; exact div_mul_cancel₀ _ den.ne'
  have eq (x : Word A) : stationary p x * edge p s x y =
      ∑ j ∈ Finset.range (y.length+1), immortalBlock p s (y.take j) *
        (stationary p x * mortalConvolution p s x (y.drop j)) := by
    simp only [edge, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have summableTerm (j : ℕ) (_ : j ∈ Finset.range (y.length+1)) :
      Summable (fun x : Word A => immortalBlock p s (y.take j) *
        (stationary p x * mortalConvolution p s x (y.drop j))) :=
    (mortalEquilibrium_summable p hp s hs (y.drop j)).mul_left _
  simp_rw [eq, Summable.tsum_finsetSum summableTerm, tsum_mul_left]
  change (∑ j ∈ Finset.range (y.length+1), immortalBlock p s (y.take j) *
      mortalEquilibrium p s (y.drop j)) = _
  have reindexed (j : ℕ) (hj : j ∈ Finset.range (y.length+1)) :
      immortalBlock p s (y.take j) * mortalEquilibrium p s (y.drop j) =
        ((1-beta)*C*letterMass p y)*(beta^j * geometricRemainder r beta (y.length-j)) := by
    have jBound : j ≤ y.length := by simpa using Finset.mem_range.mp hj
    have coeff := mortalEquilibrium_formula p hp s hs (y.drop j)
    change mortalEquilibrium p s (y.drop j) =
      C * geometricRemainder r beta (y.drop j).length * letterMass p (y.drop j) at coeff
    rw [coeff]
    change ((1-beta)*beta^(y.take j).length * letterMass p (y.take j)) *
        (C * geometricRemainder r beta (y.drop j).length * letterMass p (y.drop j)) = _
    rw [List.length_take, min_eq_left jBound, List.length_drop]
    calc
      _ = ((1-beta)*C*(letterMass p (y.take j)*letterMass p (y.drop j))) *
          (beta^j * geometricRemainder r beta (y.length-j)) := by ring
      _ = _ := by rw [letterMass_split p y j]
  have merged := Finset.sum_congr rfl reindexed
  rw [merged, ← Finset.mul_sum, geometric_convolution, remove]
  unfold stationary
  change (1-r)*letterMass p y*r^y.length = (1-r)*r^y.length*letterMass p y
  ring

end FastFlank
