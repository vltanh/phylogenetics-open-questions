module

public import ProfileOnlyEM.Defs

/-! Pruning and finite optimization for equilibrium profiles. -/

@[expose] public section

namespace ProfileOnlyEM

open scoped BigOperators

private theorem value_append {A : Type} [Fintype A] {r : ℕ}
    (l t : Polynomial A r) (p : Profile A r) :
    polynomialValue (l ++ t) p = polynomialValue l p + polynomialValue t p := by
  simp [polynomialValue]

private theorem value_constant {A : Type} [Fintype A] {r : ℕ}
    (x : ℝ) (p : Profile A r) : polynomialValue (constantTerm x) p = x := by
  simp [polynomialValue, constantTerm, monomial]

private theorem value_coordinate {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (i : Fin r × A) (p : Profile A r) : polynomialValue (coordinate i) p = p i := by
  simp [polynomialValue, coordinate, monomial, Finset.mem_univ]

private theorem value_scale {A : Type} [Fintype A] {r : ℕ}
    (x : ℝ) (l : Polynomial A r) (p : Profile A r) :
    polynomialValue (scale x l) p = x * polynomialValue l p := by
  induction l with
  | nil => simp [scale, polynomialValue]
  | cons h l ih =>
    rcases h with ⟨n,a⟩
    simp only [scale, polynomialValue, List.map_cons, List.sum_cons] at *
    rw [ih]
    ring

private theorem value_multiply {A : Type} [Fintype A] {r : ℕ}
    (l t : Polynomial A r) (p : Profile A r) :
    polynomialValue (multiply l t) p = polynomialValue l p * polynomialValue t p := by
  have factor (n : Count A r) (a : ℝ) :
      polynomialValue (t.map (fun (m,b) => (fun i => n i+m i,a*b))) p =
        (a * monomial p n) * polynomialValue t p := by
    induction t with
    | nil => simp [polynomialValue]
    | cons h t ih =>
      rcases h with ⟨m,b⟩
      simp only [List.map_cons, polynomialValue, List.sum_cons] at *
      rw [ih]
      have hm : monomial p (fun i => n i + m i) = monomial p n * monomial p m := by
        simp only [monomial, pow_add, Finset.prod_mul_distrib]
      rw [hm]
      ring
  induction l with
  | nil => simp [multiply, polynomialValue]
  | cons h l ih =>
    rcases h with ⟨n,a⟩
    unfold multiply at *
    rw [List.flatMap_cons, value_append, factor, ih]
    simp only [polynomialValue, List.map_cons, List.sum_cons]
    ring

private theorem value_origin {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (v : A → Polynomial A r) (p : Profile A r) :
    polynomialValue (origin c v) p = ∑ a, p (c,a) * polynomialValue (v a) p := by
  classical
  unfold origin sumPoly
  let f : A → Polynomial A r := fun a => multiply (coordinate (c,a)) (v a)
  have flatten (l : List A) :
      polynomialValue (l.map f).flatten p = (l.map (fun a => polynomialValue (f a) p)).sum := by
    induction l with
    | nil => simp [polynomialValue]
    | cons a l ih => simp [List.flatten_cons, value_append, ih]
  change polynomialValue ((Finset.univ : Finset A).toList.map f).flatten p = _
  rw [flatten, Finset.sum_map_toList]
  simp [f, value_multiply, value_coordinate]

/-- The reduced messages evaluate to the ordinary pruning likelihood conditional on the input letter. -/
theorem conditionalPruning
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r)
    (hp : PositiveProfiles p) (a : A) :
    let m := residueMessage c t
    polynomialValue m.1 p + polynomialValue (m.2 a) p =
      conditionalResidue (fun b => p (c,b)) t a := by
  have step (u : ResidueTree A) (s : ℝ)
      (ih : ∀ b, polynomialValue (residueMessage c u).1 p +
          polynomialValue ((residueMessage c u).2 b) p =
          conditionalResidue (fun b => p (c,b)) u b) (b : A) :
      let child := childMessage c s (residueMessage c u)
      polynomialValue child.1 p + polynomialValue (child.2 b) p =
        s * conditionalResidue (fun x => p (c,x)) u b +
          (1-s) * (∑ x, p (c,x) * conditionalResidue (fun y => p (c,y)) u x) := by
    simp only [childMessage, value_append, value_scale, value_origin, ← ih]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp c).1.2, one_mul]
    ring
  induction t generalizing a with
  | tip obs =>
    cases obs with
    | none => simp [residueMessage, conditionalResidue, polynomialValue, constantTerm, monomial]
    | some w =>
      by_cases h : a = w <;> simp [residueMessage, conditionalResidue, h, polynomialValue,
        constantTerm, monomial]
  | unary s u ih =>
    exact step u s (fun b => ih b) a
  | binary s u q v ihu ihv =>
    have h₁ := step u s (fun b => ihu b) a
    have h₂ := step v q (fun b => ihv b) a
    simp only [residueMessage, combine, conditionalResidue, value_multiply, value_append]
    rw [← h₁, ← h₂]
    ring

/-- Integrating the input mark yields the same site probability as ordinary pruning. -/
theorem sitePruningValue
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r) (hp : PositiveProfiles p) :
    polynomialValue (residuePolynomial c t) p = finiteTreeMass (fun a => p (c,a)) t := by
  simp only [residuePolynomial, finiteTreeMass, value_append, value_origin,
    ← conditionalPruning c t p hp]
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp c).1.2]


private def bounded {A : Type} [Fintype A] {r : ℕ} (p : Polynomial A r) (d : ℕ) : Prop :=
  ∀ mon ∈ p, 0 ≤ mon.2 ∧ (∑ i, mon.1 i) ≤ d

private theorem bounded_append {A : Type} [Fintype A] {r d : ℕ}
    {p q : Polynomial A r} (hp : bounded p d) (hq : bounded q d) :
    bounded (p ++ q) d := by
  intro mon h
  exact (List.mem_append.mp h).elim (hp mon) (hq mon)

private theorem bounded_scale {A : Type} [Fintype A] {r d : ℕ}
    {p : Polynomial A r} {x : ℝ} (hp : bounded p d) (hx : 0 ≤ x) :
    bounded (scale x p) d := by
  intro mon h
  obtain ⟨⟨n,w⟩, hw, rfl⟩ := List.mem_map.mp h
  exact ⟨mul_nonneg hx (hp _ hw).1, (hp _ hw).2⟩

private theorem bounded_multiply {A : Type} [Fintype A] {r d e : ℕ}
    {p q : Polynomial A r} (hp : bounded p d) (hq : bounded q e) :
    bounded (multiply p q) (d+e) := by
  intro mon h
  obtain ⟨⟨n,w⟩, hw, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨m,v⟩, hmem, rfl⟩ := List.mem_map.mp hv
  simp only [Finset.sum_add_distrib]
  exact ⟨mul_nonneg (hp _ hw).1 (hq (m,v) hmem).1, Nat.add_le_add (hp (n,w) hw).2 (hq (m,v) hmem).2⟩

private theorem bounded_origin {A : Type} [Fintype A] [DecidableEq A] {r d : ℕ}
    (c : Fin r) (v : A → Polynomial A r)
    (hv : ∀ a mon, mon ∈ v a → 0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d) :
    bounded (origin c v) d := by
  classical
  intro mon h
  obtain ⟨q, hq, h⟩ := List.mem_flatten.mp h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨n,w⟩, hw, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨m,z⟩, hz, rfl⟩ := List.mem_map.mp h
  simp only [coordinate, List.mem_singleton, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl,rfl⟩
  simpa [Finset.sum_add_distrib, Nat.add_comm] using hv a (m,z) hz

set_option maxHeartbeats 600000 in
private theorem bounded_messages {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (ht : t.valid) :
    let m := residueMessage c t
    bounded m.1 t.labels.length ∧ ∀ a mon, mon ∈ m.2 a →
      0 ≤ mon.2 ∧ (∑ i, mon.1 i) + 1 ≤ t.labels.length := by
  have child {s : ℝ} {d : ℕ} {m : Message A r} (hs : s ∈ Set.Icc 0 1)
      (hu : bounded m.1 d)
      (hv : ∀ a mon, mon ∈ m.2 a → 0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d) :
      bounded (childMessage c s m).1 d ∧
      ∀ a mon, mon ∈ (childMessage c s m).2 a →
        0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d := by
    constructor
    · exact bounded_append hu (bounded_scale (bounded_origin c m.2 hv) (sub_nonneg.mpr hs.2))
    · intro a mon hm
      obtain ⟨⟨n,w⟩, hw, rfl⟩ := List.mem_map.mp hm
      exact ⟨mul_nonneg hs.1 (hv a _ hw).1, (hv a _ hw).2⟩
  have join {d e : ℕ} {m n : Message A r}
      (hu : bounded m.1 d) (hw : bounded n.1 e)
      (hv : ∀ a mon, mon ∈ m.2 a → 0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d)
      (hz : ∀ a mon, mon ∈ n.2 a → 0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ e) :
      bounded (combine m n).1 (d+e) ∧
      ∀ a mon, mon ∈ (combine m n).2 a →
        0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d+e := by
    constructor
    · exact bounded_multiply hu hw
    · intro a mon hm
      have merge {p q : Polynomial A r} (hp : bounded p d) (hq : bounded q e)
          (hpr : ∀ x ∈ p, ∀ y ∈ q, (∑ i, x.1 i) + (∑ i, y.1 i) + 1 ≤ d+e)
          (hm : mon ∈ multiply p q) : 0 ≤ mon.2 ∧ (∑ i, mon.1 i)+1 ≤ d+e := by
        obtain ⟨⟨i,u⟩, hi, h⟩ := List.mem_flatMap.mp hm
        obtain ⟨⟨j,v⟩, hj, rfl⟩ := List.mem_map.mp h
        simpa only [Finset.sum_add_distrib] using
          And.intro (mul_nonneg (hp _ hi).1 (hq _ hj).1) (hpr _ hi _ hj)
      have hv' : bounded (m.2 a) d := fun x hx => ⟨(hv a x hx).1, by
        have := (hv a x hx).2
        omega⟩
      have hz' : bounded (n.2 a) e := fun x hx => ⟨(hz a x hx).1, by
        have := (hz a x hx).2
        omega⟩
      rcases List.mem_append.mp hm with h | h
      · rcases List.mem_append.mp h with h | h
        · exact merge hu hz' (fun x hx y hy => by
            have := (hu x hx).2
            have := (hz a y hy).2
            omega) h
        · exact merge hv' hw (fun x hx y hy => by
            have := (hv a x hx).2
            have := (hw y hy).2
            omega) h
      · exact merge hv' hz' (fun x hx y hy => by
          have := (hv a x hx).2
          have := (hz a y hy).2
          omega) h
  induction t with
  | tip obs =>
    cases obs with
    | none => simp [residueMessage, ResidueTree.labels, bounded, constantTerm]
    | some y =>
      simp only [residueMessage, ResidueTree.labels, List.length_singleton]
      refine ⟨by simp [bounded], fun a mon hm => ?_⟩
      by_cases h : a = y
      · rw [ite_eq_left h] at hm
        simp only [constantTerm, List.mem_singleton] at hm
        subst mon
        simp
      · rw [ite_eq_right h] at hm
        exact (List.not_mem_nil hm).elim
  | unary s u ih =>
    exact child ht.1 (ih ht.2).1 (ih ht.2).2
  | binary s u q v ihu ihv =>
    have first := child ht.1 (ihu ht.2.1).1 (ihu ht.2.1).2
    have second := child ht.2.2.1 (ihv ht.2.2.2).1 (ihv ht.2.2.2).2
    simpa only [residueMessage, ResidueTree.labels, List.length_append] using
      join first.1 second.1 first.2 second.2

/-- The reduced pruning polynomial has nonnegative coefficients and degree bounded by the observations. -/
theorem sitePruning
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r)
    (ht : t.valid) (hp : PositiveProfiles p) :
    polynomialValue (residuePolynomial c t) p = finiteTreeMass (fun a => p (c,a)) t ∧
    ∀ mon ∈ residuePolynomial c t, 0 ≤ mon.2 ∧
      (∑ i, mon.1 i) ≤ t.labels.length := by
  refine ⟨sitePruningValue c t p hp, ?_⟩
  apply bounded_append (bounded_messages c t ht).1
  exact bounded_origin c _ (bounded_messages c t ht).2

private theorem monomialSplit {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (p : Profile A r) (n : Count A r) (i : Fin r × A) :
    monomial p n = p i ^ n i * ∏ j ∈ Finset.univ.erase i, p j ^ n j := by
  exact (Finset.mul_prod_erase Finset.univ (fun j => p j ^ n j) (Finset.mem_univ i)).symm

/-- The logarithmic coordinate derivative gives the expected visible draw count. -/
theorem visibleCountDerivative
    {A : Type} [Fintype A] [DecidableEq A] {r m : ℕ}
    (a : Exponents A r m → ℝ) (p : Profile A r) (i : Fin r × A)
    (hp : PositiveProfiles p) (hL : 0 < aggregateValue a p) :
    HasDerivAt (fun x : ℝ => aggregateValue a (Function.update p i x))
      (posteriorCount a p i * aggregateValue a p / p i) (p i) := by
  classical
  have pi_pos : 0 < p i := (hp i.1).2 i.2
  unfold posteriorCount
  rw [div_mul_cancel₀ _ hL.ne', Finset.sum_div]
  unfold aggregateValue
  apply HasDerivAt.fun_sum
  intro n _
  let tail : ℝ := ∏ j ∈ Finset.univ.erase i, p j ^ (n j).val
  have split (x : ℝ) :
      monomial (Function.update p i x) (fun j => (n j).val) = x ^ (n i).val * tail := by
    rw [monomialSplit _ _ i, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [split, monomialSplit p _ i]
  have h := (((hasDerivAt_id (p i)).pow (n i).val).mul_const tail).const_mul (a n)
  simp only [Pi.pow_apply, id_eq, mul_one] at h
  convert h using 1
  rw [show (∏ j ∈ Finset.univ.erase i, p j ^ (n j).val) = tail from rfl]
  cases (n i).val with
  | zero => simp
  | succ k =>
    simp [pow_succ]
    field_simp [pi_pos.ne']


/-- Positive classwise counts give the unique normalized maximizer of the log surrogate. -/
theorem surrogateOptimum
    {A : Type} [Fintype A] {r : ℕ}
    (tallies beta : Profile A r) (hpos : ∀ i, 0 < tallies i + beta i)
    (hA : Fin r → Nonempty A) :
    let q := emProfiles tallies beta
    let surrogate : Profile A r → ℝ := fun z => ∑ i, (tallies i + beta i) * Real.log (z i)
    PositiveProfiles q ∧
      ∀ z, PositiveProfiles z →
        surrogate z ≤ surrogate q ∧ (surrogate z = surrogate q → z = q) := by
  classical
  let w : Profile A r := fun i => tallies i + beta i
  let d : Fin r → ℝ := fun c => ∑ a, w (c,a)
  let q := emProfiles tallies beta
  have q_eq (c : Fin r) (a : A) : q (c,a) = w (c,a) / d c := rfl
  have dpos (c : Fin r) (a : A) : 0 < d c :=
    Finset.sum_pos' (fun i _ => (hpos (c,i)).le) ⟨a, Finset.mem_univ a, hpos (c,a)⟩
  have qpos (i : Fin r × A) : 0 < q i := by
    rcases i with ⟨c,a⟩
    exact div_pos (hpos _) (dpos c a)
  have hq : PositiveProfiles q := by
    intro c
    refine ⟨⟨fun a => (qpos (c,a)).le, ?_⟩, fun a => qpos (c,a)⟩
    simp only [q_eq, ← Finset.sum_div]
    exact div_self (dpos c (hA c).some).ne'
  refine ⟨hq, fun z hz => ?_⟩
  change (∑ i, w i * Real.log (z i)) ≤ (∑ i, w i * Real.log (q i)) ∧
    ((∑ i, w i * Real.log (z i)) = (∑ i, w i * Real.log (q i)) → z = q)
  have zpos (i : Fin r × A) : 0 < z i := (hz i.1).2 i.2
  let gap : Fin r × A → ℝ := fun i => w i * Real.log (z i / q i)
  let upper : Fin r × A → ℝ := fun i => w i * (z i / q i - 1)
  have hupper (i : Fin r × A) : gap i ≤ upper i := by
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (zpos i) (qpos i))) (hpos i).le
  have upper_eq (c : Fin r) (a : A) : upper (c,a) = d c * z (c,a) - w (c,a) := by
    dsimp only [upper]
    rw [q_eq]
    have hw : w (c,a) ≠ 0 := (hpos (c,a)).ne'
    field_simp [hw, (dpos c a).ne']
  have sum_upper : ∑ i, upper i = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro c _
    simp only [upper_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, (hz c).1.2, mul_one, d, sub_self]
  have diff : ∑ i, gap i = (∑ i, w i * Real.log (z i)) - (∑ i, w i * Real.log (q i)) := by
    simp [gap, Real.log_div (zpos _).ne' (qpos _).ne', mul_sub, Finset.sum_sub_distrib]
  constructor
  · have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hupper i)
    rw [diff, sum_upper, sub_nonpos] at h
    exact h
  · intro heq
    by_contra hne
    have ⟨i, hi⟩ : ∃ i, z i ≠ q i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hi' : z i / q i ≠ 1 := by
      intro h
      apply hi
      simpa using (div_eq_iff (qpos i).ne').mp h
    have hstrict : gap i < upper i :=
      mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (zpos i) (qpos i)) hi') (hpos i)
    have h := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hupper j)
      ⟨i, Finset.mem_univ i, hstrict⟩
    rw [diff, sum_upper, heq, sub_self] at h
    exact (lt_irrefl 0 h)

private theorem monomialPos {A : Type} [Fintype A] {r : ℕ}
    {p : Profile A r} (hp : PositiveProfiles p) (n : Count A r) :
    0 < monomial p n := by
  exact Finset.prod_pos (fun i _ => pow_pos ((hp i.1).2 i.2) _)

private theorem emLikelihoodBound {A : Type} [Fintype A] {r m : ℕ}
    (a : Exponents A r m → ℝ) (p z : Profile A r)
    (hn : ∀ n, 0 ≤ a n) (hp : PositiveProfiles p) (hz : PositiveProfiles z)
    (hl : 0 < aggregateValue a p) :
    0 < aggregateValue a z ∧
      (∑ i, posteriorCount a p i * (Real.log (z i) - Real.log (p i))) ≤
        Real.log (aggregateValue a z) - Real.log (aggregateValue a p) := by
  classical
  let P : Exponents A r m → ℝ := fun n => monomial p (fun i => (n i).val)
  let Z : Exponents A r m → ℝ := fun n => monomial z (fun i => (n i).val)
  let L := aggregateValue a p
  let w : Exponents A r m → ℝ := fun n => a n * P n / L
  have ppos (n : Exponents A r m) : 0 < P n := monomialPos hp _
  have zpos (n : Exponents A r m) : 0 < Z n := monomialPos hz _
  have wp (n : Exponents A r m) : 0 ≤ w n :=
    div_nonneg (mul_nonneg (hn n) (ppos n).le) hl.le
  have ws : ∑ n, w n = 1 := by
    change (∑ n, a n * P n / L) = 1
    rw [← Finset.sum_div, show (∑ n, a n * P n) = L from rfl, div_self hl.ne']
  have zL : 0 < aggregateValue a z := by
    have h : 0 < ∑ n, a n * P n := hl
    obtain ⟨n, _, hn'⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun n _ => mul_nonneg (hn n) (ppos n).le)).mp h
    have ha : 0 < a n := pos_of_mul_pos_left hn' (ppos n).le
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hn j) (zpos j).le)
      ⟨n, Finset.mem_univ n, mul_pos ha (zpos n)⟩
  have weightedRatio :
      ∑ n, w n * (Z n / P n) = aggregateValue a z / L := by
    change (∑ n, a n * P n / L * (Z n / P n)) = (∑ n, a n * Z n) / L
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    field_simp [hl.ne', (ppos n).ne']
  have logRatio (n : Exponents A r m) :
      Real.log (Z n / P n) =
        ∑ i, ((n i).val : ℝ) * (Real.log (z i) - Real.log (p i)) := by
    rw [Real.log_div (zpos n).ne' (ppos n).ne']
    have logMon (v : Profile A r) (hv : PositiveProfiles v) :
        Real.log (monomial v (fun i => (n i).val)) = ∑ i, ((n i).val : ℝ) * Real.log (v i) := by
      unfold monomial
      rw [Real.log_prod (fun i _ => pow_ne_zero _ ((hv i.1).2 i.2).ne')]
      simp only [Real.log_pow]
    change Real.log (monomial z (fun i => (n i).val)) -
      Real.log (monomial p (fun i => (n i).val)) = _
    simp only [logMon z hz, logMon p hp, mul_sub, Finset.sum_sub_distrib]
  have expectation (i : Fin r × A) :
      posteriorCount a p i = ∑ n, w n * ((n i).val : ℝ) := by
    unfold posteriorCount
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [w, P, L]
    ring
  have jensen := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
    (t := Finset.univ) (w := w) (p := fun n => Z n / P n)
    (fun n _ => wp n) ws (fun n _ => div_pos (zpos n) (ppos n))
  simp only [smul_eq_mul, weightedRatio] at jensen
  rw [Real.log_div zL.ne' (show L ≠ 0 from hl.ne')] at jensen
  refine ⟨zL, le_trans ?_ jensen⟩
  simp_rw [logRatio, expectation, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- The positive pseudocount update uniquely optimizes the surrogate and improves the objective. -/
theorem penalizedUpdate
    {A : Type} [Fintype A] {r m F : ℕ}
    (a : Fin F → Exponents A r m → ℝ) (beta p : Profile A r)
    (hn : ∀ f n, 0 ≤ a f n) (hb : ∀ i, 0 < beta i) (hp : PositiveProfiles p)
    (hl : ∀ f, 0 < aggregateValue (a f) p) :
    let counts : Profile A r := fun i => ∑ f, posteriorCount (a f) p i
    let q := emProfiles counts beta
    let surrogate : Profile A r → ℝ :=
      fun z => ∑ i, (counts i + beta i) * Real.log (z i)
    PositiveProfiles q ∧ (∀ f, 0 < aggregateValue (a f) q) ∧
    (∀ z, PositiveProfiles z →
      surrogate z ≤ surrogate q ∧ (surrogate z = surrogate q → z = q)) ∧
    penalized a beta p ≤ penalized a beta q ∧
      (p ≠ q → penalized a beta p < penalized a beta q) := by
  classical
  let counts : Profile A r := fun i => ∑ f, posteriorCount (a f) p i
  let q := emProfiles counts beta
  let surrogate : Profile A r → ℝ := fun z => ∑ i, (counts i + beta i) * Real.log (z i)
  have hcount (i : Fin r × A) : 0 ≤ counts i := by
    apply Finset.sum_nonneg
    intro f _
    unfold posteriorCount
    exact div_nonneg (Finset.sum_nonneg (fun n _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn f n)) (monomialPos hp _).le)) (hl f).le
  have hA (c : Fin r) : Nonempty A := by
    by_contra h
    have : IsEmpty A := not_nonempty_iff.mp h
    simpa using (hp c).1.2
  obtain ⟨hq, hsur⟩ := surrogateOptimum counts beta (fun i => add_pos_of_nonneg_of_pos (hcount i) (hb i)) hA
  have hL (f : Fin F) := emLikelihoodBound (a f) p q (hn f) hp hq (hl f)
  refine ⟨hq, fun f => (hL f).1, hsur, ?_⟩
  have diffsum :
      surrogate q - surrogate p ≤ penalized a beta q - penalized a beta p := by
    let d : Fin r × A → ℝ := fun i => Real.log (q i) - Real.log (p i)
    have h := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => (hL f).2)
    rw [Finset.sum_comm] at h
    simp_rw [← Finset.sum_mul] at h
    rw [Finset.sum_sub_distrib] at h
    change (∑ i, counts i * d i) ≤ _ at h
    have hsur' : surrogate q - surrogate p = (∑ i, counts i * d i) + ∑ i, beta i * d i := by
      simp only [surrogate, d, mul_sub, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsur']
    simp only [penalized, d, mul_sub, Finset.sum_sub_distrib] at h ⊢
    linarith
  obtain ⟨hle, heq⟩ := hsur p hp
  refine ⟨by linarith, fun hne => ?_⟩
  have hlt : surrogate p < surrogate q := lt_of_le_of_ne hle (fun h => hne (heq h))
  linarith


/-- Distinct trailing geometric ratios make the one-site design matrix invertible. -/
theorem oneSiteDesignInvertible
    {A : Type} [Fintype A] {r : ℕ} (m : OneSite A r) (hm : m.Valid) :
    Matrix.det (design m) ≠ 0 := by
  classical
  let L : Matrix (Fin r) (Fin r) ℝ :=
    fun s j => if j.val ≤ s.val then m.leading^(s.val-j.val) else 0
  let w : Fin r → ℝ := fun c => m.weight c * (1-m.leading) * (1-m.trailing c)
  have hw (c : Fin r) : 0 < w c :=
    mul_pos (mul_pos (hm.2.1 c) (sub_pos.mpr hm.2.2.2.2.1))
      (sub_pos.mpr (hm.2.2.2.2.2.1 c).2)
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L]
    · simp [L]
    · intro i j hij
      have h : ¬j.val ≤ i.val := Nat.not_le_of_lt hij
      exact ite_eq_right h
  have hD : design m = L * (Matrix.vandermonde m.trailing).transpose * Matrix.diagonal w := by
    ext s c
    rw [Matrix.mul_diagonal]
    simp only [design, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde, Matrix.of_apply]
    rw [mul_comm (w c)]
    congr 1
    change (∑ j ∈ Finset.range (s.val+1), m.leading^(s.val-j) * m.trailing c ^ j) =
      ∑ j : Fin r, (if j.val ≤ s.val then m.leading^(s.val-j.val) else 0) * m.trailing c ^ j.val
    rw [Fin.sum_univ_eq_sum_range (f := fun j =>
      (if j ≤ s.val then m.leading^(s.val-j) else 0) * m.trailing c ^ j)]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hr : (Finset.range r).filter (fun j => j ≤ s.val) = Finset.range (s.val+1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have := s.isLt
      omega
    rw [hr]
  rw [hD, Matrix.det_mul, Matrix.det_mul, hL, one_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hm.2.2.2.2.2.2.1)
    (Finset.prod_ne_zero_iff.mpr (fun c _ => (hw c).ne'))

/-- Equality of the one-site linear summaries identifies every class profile. -/
theorem oneSiteFromSummaries
    {A : Type} [Fintype A] {r : ℕ} (m : OneSite A r) (hm : m.Valid)
    (p q : Profile A r)
    (h : ∀ s a, (∑ c, design m s c * p (c,a)) = ∑ c, design m s c * q (c,a)) :
    p = q := by
  funext i
  rcases i with ⟨c,a⟩
  have heq : (design m).mulVec (fun j => p (j,a)) =
      (design m).mulVec (fun j => q (j,a)) := by
    funext s
    exact h s a
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero (oneSiteDesignInvertible m hm) heq) c

end ProfileOnlyEM
