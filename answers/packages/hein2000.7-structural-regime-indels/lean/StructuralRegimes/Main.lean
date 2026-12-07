module

public import StructuralRegimes.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace StructuralRegimesResults

open StructuralRegimes

variable {c a : ℕ}

private def start (m : Model c a) (p : Option (Fin c)) (h : Fin c) : ℝ :=
  match p with
  | none => m.category h
  | some k => m.next k h

private theorem start_pos (m : Model c a) (p : Option (Fin c)) (k : Fin c) :
    0 < start m p k := by
  cases p with
  | none => exact m.category_dist.1 k
  | some h => exact (m.next_dist h).1 k

private theorem start_sum (m : Model c a) (p : Option (Fin c)) :
    ∑ k : Fin c, start m p k = 1 := by
  cases p with
  | none => exact m.category_dist.2
  | some h => exact (m.next_dist h).2

private theorem chain_sum (m : Model c a) (p : Option (Fin c)) (n : ℕ) :
    ∑ f : Fin n → Mark c a, chainMass m p (List.ofFn f) = 1 := by
  induction n generalizing p with
  | zero => simp [chainMass]
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => Mark c a)
    rw [← Equiv.sum_comp E]
    rw [Fintype.sum_prod_type]
    simp only [E, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, chainMass]
    change (∑ x : Mark c a, ∑ f : Fin n → Mark c a,
      start m p x.1 * m.emission x.1 x.2 * chainMass m (some x.1) (List.ofFn f)) = 1
    simp only [← Finset.mul_sum, ih, mul_one, Fintype.sum_prod_type, (m.emission_dist _).2]
    exact start_sum m p

/-- The mass of all marked words at a given length is the length probability. -/
theorem length_mass (m : Model c a) (n : ℕ) :
    (∑ x ∈ wordsAtLength c a n, wordMass m x) = m.lengthLaw n := by
  classical
  rw [wordsAtLength, Finset.sum_image (fun x _ y _ h => List.ofFn_injective h)]
  simp only [wordMass, List.length_ofFn, ← Finset.mul_sum, chain_sum, mul_one]

private noncomputable def gap (m : Model c a) (p q : Option (Fin c)) (k : Fin c) : ℝ :=
  match q with
  | none => start m p k
  | some h => start m p k * m.next k h / start m p h

private theorem gap_pos (m : Model c a) (p q : Option (Fin c)) (k : Fin c) :
    0 < gap m p q k := by
  cases q with
  | none => exact start_pos m p k
  | some h => exact div_pos (mul_pos (start_pos m p k) ((m.next_dist k).1 h)) (start_pos m p h)

private theorem gap_cons (m : Model c a) (p : Option (Fin c)) (x : Word c a) (u : Mark c a) :
    chainMass m p (u :: x) =
      chainMass m p x * gap m p (x.head?.map Prod.fst) u.1 * m.emission u.1 u.2 := by
  cases x with
  | nil => cases p <;> simp [chainMass, gap, start]
  | cons v x =>
    simp only [List.head?_cons, Option.map_some, gap, chainMass]
    change start m p u.1 * m.emission u.1 u.2 *
      (m.next u.1 v.1 * m.emission v.1 v.2 * chainMass m (some v.1) x) =
      start m p v.1 * m.emission v.1 v.2 * chainMass m (some v.1) x *
        (start m p u.1 * m.next u.1 v.1 / start m p v.1) * m.emission u.1 u.2
    field_simp [(start_pos m p v.1).ne']

private theorem chain_insert (m : Model c a) (p : Option (Fin c)) (x : Word c a)
    (j : ℕ) (hj : j ≤ x.length) (u : Mark c a) :
    chainMass m p (insert x j u) =
      chainMass m p x *
        gap m (if j = 0 then p else (x[j-1]?).map Prod.fst)
          ((x[j]?).map Prod.fst) u.1 * m.emission u.1 u.2 := by
  induction j generalizing x p with
  | zero =>
    simpa [StructuralRegimes.insert, List.head?_eq_getElem?] using gap_cons m p x u
  | succ j ih =>
    cases x with
    | nil => simp at hj
    | cons v x =>
      have hx : j ≤ x.length := Nat.le_of_succ_le_succ hj
      have left :
          (((v :: x)[j]?).map Prod.fst) =
            if j = 0 then some v.1 else (x[j - 1]?).map Prod.fst := by
        cases j <;> simp
      have step : insert (v :: x) (j+1) u = v :: insert x j u := rfl
      rw [step]
      simp only [chainMass, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_cons_succ]
      rw [left, ih (some v.1) x hx]
      ring

private theorem bridge_eq (m : Model c a) (x : Word c a) (j : ℕ) (k : Fin c) :
    bridge m x j k = gap m (if j = 0 then none else (x[j-1]?).map Prod.fst)
      ((x[j]?).map Prod.fst) k := by
  unfold bridge
  generalize (if j = 0 then none else (x[j-1]?).map Prod.fst) = p
  generalize (x[j]?).map Prod.fst = q
  cases p <;> cases q <;> rfl

private theorem insert_len (x : Word c a) (j : ℕ) (hj : j ≤ x.length) (u : Mark c a) :
    (insert x j u).length = x.length + 1 := by
  simp [StructuralRegimes.insert, Nat.min_eq_left hj]
  omega

private theorem chain_insert_bridge (m : Model c a) (x : Word c a) (j : ℕ)
    (hj : j ≤ x.length) (u : Mark c a) :
    chainMass m none (insert x j u) =
      chainMass m none x * bridge m x j u.1 * m.emission u.1 u.2 := by
  rw [bridge_eq]
  exact chain_insert m none x j hj u

/-- A single marked insertion has the same stationary flow as its reverse deletion. -/
theorem birth_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (hj : j ≤ x.length) (u : Mark c a) :
    wordMass m x * birth m x j u = wordMass m (insert x j u) * m.death u.1 := by
  simp only [wordMass, birth, insert_len x j hj u, chain_insert_bridge m x j hj u]
  field_simp [(m.length_pos x.length).ne']

/-- A one-category geometric equilibrium gives the TKF91 birth rate. -/
theorem tkf_birth {a : ℕ} (m : Model 1 a) (rho : ℝ)
    (hrho : 0 < rho ∧ rho < 1)
    (hgeom : ∀ n, m.lengthLaw n = (1 - rho) * rho ^ n)
    (x : Word 1 a) (j : ℕ) (_hj : j ≤ x.length) (u : Mark 1 a) :
    birth m x j u = rho * m.death u.1 * m.emission u.1 u.2 := by
  have hc (k : Fin 1) : m.category k = 1 := by
    fin_cases k
    simpa [Fin.sum_univ_one] using m.category_dist.2
  have ht (k h : Fin 1) : m.next k h = 1 := by
    fin_cases h
    simpa [Fin.sum_univ_one] using (m.next_dist k).2
  have hbridge : bridge m x j u.1 = 1 := by
    rw [bridge_eq]
    generalize (if j = 0 then none else (x[j-1]?).map Prod.fst) = l
    generalize (x[j]?).map Prod.fst = r
    cases l <;> cases r <;> simp [gap, start, hc, ht]
  have hratio : m.lengthLaw (x.length+1) / m.lengthLaw x.length = rho := by
    rw [hgeom, hgeom, pow_succ]
    field_simp [hrho.1.ne', (sub_pos.mpr hrho.2).ne']
  simp [birth, hratio, hbridge]


private theorem restore_site (x : Word c a) (j : ℕ) (u : Mark c a) (hu : x[j]? = some u) :
    insert (remove x j) j u = x := by
  induction j generalizing x with
  | zero =>
    cases x with
    | nil => simp at hu
    | cons v bs =>
      have heq : v = u := Option.some.inj hu
      simpa [StructuralRegimes.insert, remove] using heq.symm
  | succ j ih =>
    cases x with
    | nil => simp at hu
    | cons v bs =>
      simpa [StructuralRegimes.insert, remove] using ih bs (by simpa using hu)

private theorem remove_site (x : Word c a) (j : ℕ) (hj : j ≤ x.length) (u : Mark c a) :
    remove (insert x j u) j = x := by
  induction j generalizing x with
  | zero => simp [StructuralRegimes.insert, remove]
  | succ j ih =>
    cases x with
    | nil => simp at hj
    | cons v bs =>
      change v :: remove (insert bs j u) j = v :: bs
      rw [ih bs (Nat.le_of_succ_le_succ hj)]

/-- Conditional category resampling balances the stationary flows at a fixed residue. -/
theorem switch_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (k : Fin c) :
    let y := insert (remove x j) j (k, u.2)
    wordMass m x * m.switch * switchProb m x j k u.2 =
      wordMass m y * m.switch * switchProb m y j u.1 u.2 := by
  let z := remove x j
  let y := insert z j (k,u.2)
  have hjx := List.getElem?_eq_some_iff.mp hu
  have hj : j ≤ z.length := by
    have hlt := hjx.choose
    simp only [z, remove, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hlt.le]
    omega
  have hx : insert z j u = x := restore_site x j u hu
  have hy : remove y j = z := remove_site z j hj (k,u.2)
  have hlen : y.length = x.length := by
    rw [← hx, insert_len z j hj u]
    exact insert_len z j hj (k,u.2)
  have mass_x : chainMass m none x =
      chainMass m none z * bridge m z j u.1 * m.emission u.1 u.2 := by
    rw [← hx, chain_insert_bridge m z j hj u]
  change wordMass m x * m.switch * switchProb m x j k u.2 =
    wordMass m y * m.switch * switchProb m y j u.1 u.2
  unfold wordMass switchProb
  rw [hlen, mass_x, show chainMass m none y = _ from chain_insert_bridge m z j hj (k,u.2), hy]
  change _ * (_ / (∑ b, bridge m z j b * m.emission b u.2)) =
    _ * (_ / (∑ b, bridge m z j b * m.emission b u.2))
  ring


/-- Category resampling is a positive probability law for the retained token. -/
theorem switch_normalized (m : Model c a) (x : Word c a) (j : ℕ) (r : Fin a) :
    positiveDistribution (fun k => switchProb m x j k r) := by
  have hC : Nonempty (Fin c) := by
    by_contra h
    have : IsEmpty (Fin c) := not_nonempty_iff.mp h
    simpa using m.category_dist.2
  let z := remove x j
  let w := fun k => bridge m z j k * m.emission k r
  have wp (k : Fin c) : 0 < w k := by
    dsimp only [w]
    rw [bridge_eq]
    exact mul_pos (gap_pos m _ _ _) ((m.emission_dist k).1 r)
  have W : 0 < ∑ k, w k :=
    Finset.sum_pos' (fun k _ => (wp k).le) ⟨hC.some, Finset.mem_univ _, wp hC.some⟩
  change (∀ k, 0 < w k / (∑ b, w b)) ∧ (∑ k, w k / (∑ b, w b)) = 1
  exact ⟨fun k => div_pos (wp k) W, by rw [← Finset.sum_div, div_self W.ne']⟩

/-- The category-specific reversible substitution matrix gives balanced single-site flows. -/
theorem substitution_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (b : Fin a) :
    let y := insert (remove x j) j (u.1,b)
    wordMass m x * m.substitution u.1 u.2 b =
      wordMass m y * m.substitution u.1 b u.2 := by
  let z := remove x j
  let y := insert z j (u.1,b)
  have hlt := (List.getElem?_eq_some_iff.mp hu).choose
  have hj : j ≤ z.length := by
    simp only [z, remove, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hlt.le]
    omega
  have hx : insert z j u = x := restore_site x j u hu
  have hlen : y.length = x.length := by
    rw [← hx, insert_len z j hj u]
    exact insert_len z j hj (u.1,b)
  have mass_x : chainMass m none x =
      chainMass m none z * bridge m z j u.1 * m.emission u.1 u.2 := by
    rw [← hx, chain_insert_bridge m z j hj u]
  change wordMass m x * m.substitution u.1 u.2 b =
    wordMass m y * m.substitution u.1 b u.2
  unfold wordMass
  rw [hlen, mass_x, show chainMass m none y = _ from chain_insert_bridge m z j hj (u.1,b)]
  simp only [mul_assoc, m.subst_balance u.1 u.2 b]

/-- In symmetric two-category interiors the birth rate has an exact regional difference. -/
theorem regional_birth_contrast {a : ℕ} (m : Model 2 a) (p : ℝ)
    (hp : 1 / 2 < p ∧ p < 1)
    (h00 : m.next 0 0 = p) (h11 : m.next 1 1 = p)
    (h01 : m.next 0 1 = 1 - p) (h10 : m.next 1 0 = 1 - p)
    (x y : Word 2 a) (j : ℕ) (hj : 0 < j) (hlen : x.length = y.length)
    (hxl : (x[j - 1]?).map Prod.fst = some 0) (hxr : (x[j]?).map Prod.fst = some 0)
    (hyl : (y[j - 1]?).map Prod.fst = some 1) (hyr : (y[j]?).map Prod.fst = some 1) :
    (∑ u : Mark 2 a, birth m x j u) - (∑ u : Mark 2 a, birth m y j u) =
      (m.lengthLaw (x.length + 1) / m.lengthLaw x.length) *
        (m.death 0 - m.death 1) * (2 * p - 1) / p := by
  have hp' : p ≠ 0 := by linarith [hp.1]
  have one_word (w : Word 2 a) :
      (∑ u : Mark 2 a, birth m w j u) =
        ∑ k : Fin 2, (m.lengthLaw (w.length+1) / m.lengthLaw w.length) *
          m.death k * bridge m w j k := by
    rw [Fintype.sum_prod_type]
    simp only [birth, ← Finset.mul_sum, (m.emission_dist _).2, mul_one]
  rw [one_word x, one_word y]
  simp only [bridge_eq, hj.ne', ↓reduceIte, hxl, hxr, hyl, hyr, gap, start,
    Fin.sum_univ_two, h00, h11, h01, h10, hlen]
  field_simp [hp', (m.length_pos y.length).ne']
  ring

/-- Finite mean makes the root tail and the stationary flux term converge to zero. -/
theorem error_vanishes {V : Type} [Fintype V] (m : Model c a) (tree : Phylogeny V) :
    Tendsto (bound m tree) atTop (𝓝 0) := by
  have partials := m.length_dist.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have tail_eq (M : ℕ) :
      (∑' n : ℕ, m.lengthLaw (M+1+n)) = 1 - ∑ n ∈ Finset.range (M+1), m.lengthLaw n := by
    have h := m.length_dist.summable.sum_add_tsum_nat_add (M+1)
    rw [m.length_dist.tsum_eq] at h
    rw [show (∑' n : ℕ, m.lengthLaw (M+1+n)) =
      ∑' n : ℕ, m.lengthLaw (n+(M+1)) by simp only [add_comm]]
    linarith
  have ht : Tendsto (fun M : ℕ => ∑' n : ℕ, m.lengthLaw (M+1+n)) atTop (𝓝 0) := by
    simp_rw [tail_eq]
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub partials
  have hterm := m.finite_mean.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (flux m) atTop (𝓝 0) := by
    change Tendsto (fun M : ℕ => (M+1 : ℝ) * m.lengthLaw (M+1) *
      ∑ k, m.category k * m.death k) atTop (𝓝 0)
    simpa [Function.comp_def] using hterm.mul_const (∑ k, m.category k * m.death k)
  change Tendsto (fun M : ℕ => (∑' n : ℕ, m.lengthLaw (M+1+n)) +
    totalTime tree * flux m M) atTop (𝓝 0)
  simpa only [mul_zero, add_zero] using ht.add (hf.const_mul (totalTime tree))


private def totalDeath (m : Model c a) (x : Word c a) : ℝ :=
  (x.map (fun u => m.death u.1)).sum

private noncomputable def expectedDeath (m : Model c a) (p : Option (Fin c)) (n : ℕ) : ℝ :=
  ∑ f : Fin n → Mark c a, chainMass m p (List.ofFn f) * totalDeath m (List.ofFn f)

private theorem expectedDeath_succ (m : Model c a) (p : Option (Fin c)) (n : ℕ) :
    expectedDeath m p (n+1) = ∑ k, start m p k * (m.death k + expectedDeath m (some k) n) := by
  unfold expectedDeath
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Mark c a)
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  simp only [E, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  have hf (u : Mark c a) :
      (∑ f : Fin n → Mark c a, chainMass m p (u :: List.ofFn f) * totalDeath m (u :: List.ofFn f)) =
        start m p u.1 * m.emission u.1 u.2 *
          (m.death u.1 + ∑ f : Fin n → Mark c a,
            chainMass m (some u.1) (List.ofFn f) * totalDeath m (List.ofFn f)) := by
    simp only [chainMass, totalDeath, List.map_cons, List.sum_cons, start, mul_assoc, ← Finset.mul_sum]
    congr 1
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, chain_sum, one_mul]
  simp_rw [hf, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_right_comm (start m p k) (m.emission k _) _, ← Finset.mul_sum,
    (m.emission_dist k).2, mul_one]

private theorem stationary_chain_mix (m : Model c a) (x : Word c a) :
    ∑ k, m.category k * chainMass m (some k) x = chainMass m none x := by
  cases x with
  | nil => simpa [chainMass] using m.category_dist.2
  | cons u x =>
    simp only [chainMass]
    simp_rw [← mul_assoc, ← Finset.sum_mul, m.stationary]

private theorem stationary_death_mean (m : Model c a) (n : ℕ) :
    expectedDeath m none n = (n : ℝ) * ∑ k, m.category k * m.death k := by
  have mixture (n : ℕ) : ∑ k, m.category k * expectedDeath m (some k) n =
      expectedDeath m none n := by
    unfold expectedDeath
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, stationary_chain_mix]
  induction n with
  | zero => simp [expectedDeath, totalDeath]
  | succ n ih =>
    rw [expectedDeath_succ]
    simp only [start, mul_add, Finset.sum_add_distrib, mixture, ih, Nat.cast_succ]
    ring

/-- The reverse deletion flow across the cutoff is the stated stationary crossing rate. -/
theorem reverse_crossing_flux (m : Model c a) (M : ℕ) :
    (∑ x ∈ wordsAtLength c a (M+1), wordMass m x *
      (x.map (fun u => m.death u.1)).sum) = flux m M := by
  classical
  rw [wordsAtLength, Finset.sum_image (fun x _ y _ h => List.ofFn_injective h)]
  simp only [wordMass, List.length_ofFn, mul_assoc, ← Finset.mul_sum]
  change m.lengthLaw (M+1) * expectedDeath m none (M+1) = _
  rw [stationary_death_mean]
  push_cast
  unfold flux
  ring

end StructuralRegimesResults
