module

public import SpectralRecovery.Model

@[expose] public section

noncomputable section

namespace SpectralRecovery.Sequence

theorem delta_zero (x : ℝ) : delta x 0 = 0 := by
  funext k
  simp [delta]

theorem delta_add (x : ℝ) (f g : Sequence) :
    delta x (fun k => f k + g k) = fun k => delta x f k + delta x g k := by
  funext k
  simp only [delta]
  ring

theorem delta_smul (x a : ℝ) (f : Sequence) :
    delta x (fun k => a * f k) = fun k => a * delta x f k := by
  funext k
  simp only [delta]
  ring

theorem delta_commute (x y : ℝ) (f : Sequence) :
    delta x (delta y f) = delta y (delta x f) := by
  funext k
  simp only [delta]
  ring

theorem applyFactors_zero (xs : List ℝ) : applyFactors xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [applyFactors, ih, delta_zero]

theorem applyFactors_add (xs : List ℝ) (f g : Sequence) :
    applyFactors xs (fun k => f k + g k) =
      fun k => applyFactors xs f k + applyFactors xs g k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [applyFactors, ih, delta_add]

theorem applyFactors_smul (xs : List ℝ) (a : ℝ) (f : Sequence) :
    applyFactors xs (fun k => a * f k) = fun k => a * applyFactors xs f k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [applyFactors, ih, delta_smul]

theorem applyFactors_delta (xs : List ℝ) (x : ℝ) (f : Sequence) :
    applyFactors xs (delta x f) = delta x (applyFactors xs f) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
      simp only [applyFactors, ih]
      exact delta_commute y x (applyFactors xs f)

theorem applyFactors_append (xs ys : List ℝ) (f : Sequence) :
    applyFactors (xs ++ ys) f = applyFactors xs (applyFactors ys f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, applyFactors, ih]

theorem applyFactors_commute (xs ys : List ℝ) (f : Sequence) :
    applyFactors xs (applyFactors ys f) = applyFactors ys (applyFactors xs f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [applyFactors, ih]
      exact (applyFactors_delta ys x (applyFactors xs f)).symm

/-- `lem:filter` A monic forward filter and its initial values determine the sequence. -/
theorem factors_zero_of_prefix (xs : List ℝ) (f : Sequence)
    (hf : applyFactors xs f = 0)
    (hinit : ∀ k < xs.length, f k = 0) : f = 0 := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
      have hg : applyFactors xs (delta x f) = 0 := by
        rw [applyFactors_delta]
        exact hf
      have hginit : ∀ k < xs.length, delta x f k = 0 := by
        intro k hk
        have h0 : f k = 0 := hinit k (by simp only [List.length_cons]; omega)
        have h1 : f (k + 1) = 0 :=
          hinit (k + 1) (by simp only [List.length_cons]; omega)
        simp only [delta, h0, h1, mul_zero, sub_zero]
      have hz : delta x f = 0 := ih (delta x f) hg hginit
      funext k
      induction k with
      | zero => exact hinit 0 (by simp)
      | succ k ihk =>
          have hstep := congrFun hz k
          simpa only [delta, ihk, mul_zero, sub_zero, Pi.zero_apply,
            Nat.succ_eq_add_one] using hstep

theorem deltaPower_zero (x : ℝ) (n : ℕ) : deltaPower x n 0 = 0 :=
  applyFactors_zero _

theorem deltaPower_add (x : ℝ) (n : ℕ) (f g : Sequence) :
    deltaPower x n (fun k => f k + g k) =
      fun k => deltaPower x n f k + deltaPower x n g k :=
  applyFactors_add _ _ _

theorem deltaPower_smul (x a : ℝ) (n : ℕ) (f : Sequence) :
    deltaPower x n (fun k => a * f k) = fun k => a * deltaPower x n f k :=
  applyFactors_smul _ _ _

theorem deltaPower_succ (x : ℝ) (n : ℕ) (f : Sequence) :
    deltaPower x (n + 1) f = delta x (deltaPower x n f) := by
  simp only [deltaPower, List.replicate_succ, applyFactors]

theorem deltaPower_succ_right (x : ℝ) (n : ℕ) (f : Sequence) :
    deltaPower x (n + 1) f = deltaPower x n (delta x f) := by
  rw [deltaPower_succ]
  exact (applyFactors_delta _ _ _).symm

theorem delta_affine (x a b : ℝ) (f : Sequence) :
    delta x (affineMul a b f) =
      fun k => affineMul (a + b) b (delta x f) k + (b * x) * f k := by
  funext k
  simp only [delta, affineMul, Nat.cast_add, Nat.cast_one]
  ring

/-- Multiplication by one affine factor increases annihilator multiplicity
by at most one. No positivity or distinctness assumptions are needed. -/
theorem affine_annihilation (x a b : ℝ) (n : ℕ) (f : Sequence)
    (hf : deltaPower x n f = 0) :
    deltaPower x (n + 1) (affineMul a b f) = 0 := by
  induction n generalizing a f with
  | zero =>
      have hf0 : f = 0 := hf
      rw [hf0]
      have ha : affineMul a b (0 : Sequence) = 0 := by
        funext k
        simp [affineMul]
      rw [ha, deltaPower_zero]
  | succ n ih =>
      have hd : deltaPower x n (delta x f) = 0 := by
        rw [← deltaPower_succ_right]
        exact hf
      have hfirst : deltaPower x (n + 1)
          (affineMul (a + b) b (delta x f)) = 0 :=
        ih (a + b) (delta x f) hd
      have hsecond : deltaPower x (n + 1) (fun k => (b * x) * f k) = 0 := by
        rw [deltaPower_smul, hf]
        funext k
        simp
      calc
        deltaPower x (n + 1 + 1) (affineMul a b f) =
            deltaPower x (n + 1) (delta x (affineMul a b f)) :=
          deltaPower_succ_right x (n + 1) _
        _ = deltaPower x (n + 1)
            (fun k => affineMul (a + b) b (delta x f) k + (b * x) * f k) := by
          rw [delta_affine]
        _ = 0 := by
          rw [deltaPower_add, hfirst, hsecond]
          funext k
          simp

theorem geometric_annihilation (x : ℝ) :
    delta x (fun k => x ^ k) = 0 := by
  funext k
  simp only [delta, pow_succ, Pi.zero_apply]
  ring

theorem factorProduct_closed (x : ℝ) (fs : List (ℝ × ℝ)) (k : ℕ) :
    factorProduct x fs k =
      x ^ k * (fs.map (fun p => p.1 + p.2 * (k : ℝ))).prod := by
  induction fs with
  | nil => simp [factorProduct]
  | cons p fs ih =>
      rcases p with ⟨a, b⟩
      simp only [factorProduct, affineMul, List.map_cons, List.prod_cons, ih]
      ring

theorem factorProduct_annihilation (x : ℝ) (fs : List (ℝ × ℝ)) :
    deltaPower x (fs.length + 1) (factorProduct x fs) = 0 := by
  induction fs with
  | nil =>
      simpa [deltaPower, applyFactors, factorProduct] using geometric_annihilation x
  | cons p fs ih =>
      rcases p with ⟨a, b⟩
      exact affine_annihilation x a b (fs.length + 1) (factorProduct x fs) ih

theorem term_annihilation (t : ExpTerm) :
    applyFactors t.annihilator t.value = 0 := by
  have hv : t.value = fun k => t.coeff * factorProduct t.node t.factors k := by
    funext k
    simp only [ExpTerm.value, factorProduct_closed]
    ring
  rw [hv, applyFactors_smul]
  have hz : applyFactors t.annihilator (factorProduct t.node t.factors) = 0 :=
    factorProduct_annihilation t.node t.factors
  rw [hz]
  funext k
  simp

theorem termSum_eq_sum (ts : List ExpTerm) (k : ℕ) :
    termSum ts k = (ts.map (fun t => t.value k)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [termSum, List.map_cons, List.sum_cons, ih]

/-- The actual endpoint sum is annihilated by the concatenated factors of
its terms. Shared nodes and zero coefficients are allowed. -/
theorem termSum_annihilation (ts : List ExpTerm) :
    applyFactors (totalFactors ts) (termSum ts) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have hfirst : applyFactors (t.annihilator ++ totalFactors ts) t.value = 0 := by
        rw [applyFactors_append, applyFactors_commute, term_annihilation,
          applyFactors_zero]
      have hsecond : applyFactors (t.annihilator ++ totalFactors ts) (termSum ts) = 0 := by
        rw [applyFactors_append, ih, applyFactors_zero]
      change applyFactors (t.annihilator ++ totalFactors ts)
        (fun k => t.value k + termSum ts k) = 0
      rw [applyFactors_add, hfirst, hsecond]
      funext k
      simp

theorem totalFactors_length_le (ts : List ExpTerm) (M : ℕ)
    (hdeg : ∀ t ∈ ts, t.factors.length < M) :
    (totalFactors ts).length ≤ ts.length * M := by
  revert hdeg
  induction ts with
  | nil => intro hdeg; simp [totalFactors]
  | cons t ts ih =>
      intro hdeg
      have ht : t.factors.length + 1 ≤ M := by
        have h := hdeg t (by simp)
        omega
      have hs : (totalFactors ts).length ≤ ts.length * M :=
        ih (fun u hu => hdeg u (by simp [hu]))
      simp only [totalFactors, List.length_append, ExpTerm.annihilator,
        List.length_replicate, List.length_cons]
      calc
        t.factors.length + 1 + (totalFactors ts).length ≤ M + ts.length * M :=
          Nat.add_le_add ht hs
        _ = (ts.length + 1) * M := by ring

/-- `lem:filter` The endpoint filter length is bounded by eight times the square of the edge budget. -/
theorem bounded_endpoint_zero (B M : ℕ) (ts : List ExpTerm)
    (hM : M ≤ 2 * B) (hcount : ts.length ≤ 2 * M)
    (hdeg : ∀ t ∈ ts, t.factors.length < M)
    (hinit : ∀ k < 8 * B * B, termSum ts k = 0) : termSum ts = 0 := by
  have hlen := totalFactors_length_le ts M hdeg
  have hprod := Nat.mul_le_mul_right M hcount
  have hsquare := Nat.mul_le_mul hM hM
  have hbound : (totalFactors ts).length ≤ 8 * B * B := by
    nlinarith
  exact factors_zero_of_prefix (totalFactors ts) (termSum ts)
    (termSum_annihilation ts) (fun k hk => hinit k (lt_of_lt_of_le hk hbound))

end SpectralRecovery.Sequence
