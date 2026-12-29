module
public import PathAdequacy.Rows
public section

namespace PathAdequacyChallenge
open PathAdequacy Finset Filter Topology
open scoped Classical
variable {n m : ℕ}

theorem reset_law (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1) (i : Fin n) :
    (∀ j, 0 ≤ reset n v i j) ∧ (∑ j, reset n v i j) = 1 := by
  sorry

theorem reset_mul (u v : ℝ) (i j : Fin n) :
    (∑ k, reset n u i k * reset n v k j) = reset n (u*v) i j := by
  sorry

theorem sister_law (v : ℝ) (i : Fin n) :
    (∑ j, reset n v i j ^ 2) = 1 - sisterDiff n v := by
  sorry

theorem triple_law (v w : ℝ) (i : Fin n) :
    (∑ j, reset n v i j ^ 2 * reset n w i j) =
      (1-sisterDiff n v)*(1-outGivenSame n v w) := by
  sorry

theorem distinct_law (s v w : ℝ) (hs : 2 ≤ s) (lo : 0 ≤ v) :
    1 - (1-sisterDiff s v) - 2*(1/s+(s-1)/s*v*w) +
      2*(1-sisterDiff s v)*(1-outGivenSame s v w) =
        sisterDiff s v * outGivenDiff s v w := by
  sorry

theorem odds (s v w : ℝ) (hl : 2 ≤ s) (hu : s ≤ 20)
    (lo : 9/10 ≤ v) (hi : v ≤ 1) (wl : 0 ≤ w) (wh : w ≤ v) :
    2 * outGivenDiff s v w * (1-outGivenSame s v w) ≤
      3 * outGivenSame s v w * (1-outGivenDiff s v w) := by
  sorry

theorem early (s v : ℝ) (hs : 3 ≤ s) (lo : 0 ≤ v) (hi : v ≤ 9/10) :
    19/150 ≤ sisterDiff s v := by
  sorry

theorem uniform_mismatch (v w : ℝ) (i j : Fin n) (ne : i ≠ j) :
    (∑ k, (1 / (n:ℝ)) * reset n v k i * reset n w k j) =
      (1 - v*w) / (n:ℝ)^2 := by
  sorry

theorem path_balance (p f r : ℕ → ℝ)
    (start : p 0*f 0 = p 1*r 1)
    (mid : ∀ i, i+2 < n →
      p i*f i + p (i+2)*r (i+2) = p (i+1)*(f (i+1)+r (i+1)))
    (i : ℕ) (hi : i+1 < n) (nz : r (i+1) ≠ 0) :
    p (i+1) = p i*f i / r (i+1) := by
  sorry

theorem geometric (p : ℕ → ℝ) (f r : ℝ)
    (step : ∀ i, i+1 < n → p (i+1) = p i*f/r)
    (i : ℕ) (hi : i < n) :
    p i = p 0 * (f/r)^i := by
  sorry

theorem counterexample : ∃ a b c u v w z : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
    0 < u ∧ 0 < v ∧ v < w ∧ 0 < z ∧
    a*u = b*v ∧ b*w = c*z ∧ b < a ∧ b < c := by
  sorry

theorem wag_excluded (Q : Mat n) (band : Band Q)
    (a r d : Fin n) (ar : a ≠ r) (ad : a ≠ d) (rd : r ≠ d) (scale : ℝ) (p : 0 < scale) :
    ¬(Q a r = scale * 0.551571 * 0.043972 ∧
      Q a d = scale * 0.509848 * 0.0390894 ∧
      Q r d = scale * 0.635346 * 0.0390894) := by
  sorry

theorem yang_comparisons :
    (-(40448.55:ℝ)) - (-42774.51) = 2325.96 ∧
    (-(36372.15:ℝ)) - (-40448.55) = 4076.40 ∧
    (-(40611.30:ℝ)) - (-42774.51) = 2163.21 := by
  sorry

theorem tp_mul (P Q : Mat n) (hp : TP P) (hq : TP Q) : TP (P * Q) := by
  sorry

theorem band_step (Q : Mat n) (hQ : Band Q) :
    ∀ᶠ m in Filter.atTop, NN (euler Q m) ∧ TP (euler Q m) := by
  sorry

theorem path_tp (P : Mat n) (hP : PathLimit P) : NN P ∧ TP P := by
  sorry

theorem pair_bound (P : Mat n) (hP : PathLimit P) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    NN (joint P v) ∧ TP (joint P v) ∧
    (∀ x, 0 ≤ edge (joint P v) x) ∧ LocalBound (edge (joint P v)) := by
  sorry

theorem switched (i l : Fin m) (x : Sample n m) :
    swapEnds i l (swapEnds i l x) = x := by
  sorry

theorem shifted (j : Fin n) (i l : Fin m) (x : Sample n m) (a : span j (x i))
    (b : loopAt j (x l)) :
    let y := swapEnds i l x
    tally (span j) x = tally (span j) y + 1 ∧
    tally (loopAt j) x = tally (loopAt j) y + 1 ∧
    tally (into j) y = tally (into j) x + 1 ∧
    tally (fromAt j) y = tally (fromAt j) x + 1 := by
  sorry

theorem edge_product (w : Obs n → ℝ) (hn : ∀ a, 0 ≤ w a) (hw : LocalBound w)
    (j : Fin n) (i l : Fin m) (x : Sample n m) (a : span j (x i)) (b : loopAt j (x l)) :
    2 * productLaw w x ≤ productLaw w (swapEnds i l x) := by
  sorry

theorem elsewhere (j k : Fin n) (ne : k ≠ j) (i l : Fin m) (x : Sample n m)
    (a : span j (x i)) (b : loopAt j (x l)) :
    let y := swapEnds i l x
    tally (span k) y = tally (span k) x ∧
    tally (loopAt k) y = tally (loopAt k) x ∧
    tally (into k) y = tally (into k) x ∧
    tally (fromAt k) y = tally (fromAt k) x := by
  sorry

theorem same_margins (j : Fin n) (i l : Fin m) (x : Sample n m)
    (a : span j (x i)) (b : loopAt j (x l)) (k : Fin n) :
    let y := swapEnds i l x
    before k y = before k x ∧ after k y = after k x ∧ occupies k y = occupies k x := by
  sorry

theorem ratio_step (j : Fin n) (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a) (hp : LocalBound w)
    (F : Sample n m → ℝ) (nn : ∀ x, 0 ≤ F x) (same : preserves j F)
    (L R : ℕ) (c : ℝ) (marg : ∀ x, F x ≠ 0 →
      before j x = L ∧ after j x = R ∧
      (occupies j x : ℝ) = L + (R:ℝ) + 2*c) (k : ℕ) :
    let a := byCount (fun x => productLaw w x * F x) (tally (span j))
    a (k+1) * (2 * (k+1:ℝ) * (c+k+1)) ≤ a k * ((L-k:ℝ)*(R-k:ℝ)) := by
  sorry

theorem compare_rows {a b : ℕ → ℝ} {L U : ℕ} (hb : ∀ k ∈ Icc L U, 0 < b k) (adj : boundedRatio a b L U)
    (g : ℕ → ℝ) (mono : Monotone g) :
    (∑ k ∈ Icc L U, a k * g k) * (∑ k ∈ Icc L U, b k) ≤
    (∑ k ∈ Icc L U, a k) * ∑ k ∈ Icc L U, b k * g k := by
  sorry

theorem fisher_bound (K D U : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : 2*b*(1-a) ≤ 3*a*(1-b)) :
    boundedRatio (fisherLaw K D U a b) (fisherRef K D U) (U-D) (min K U) ∧
      ∀ y ∈ Icc (U-D) (min K U), 0 < fisherRef K D U y := by
  sorry

theorem bino_bound (N : ℕ) (p r : ℝ) (lo : 0 ≤ p) (le : p ≤ r) (hi : r < 1)
    (pos : 0 < r) :
    boundedRatio (bino N p) (bino N r) 0 N ∧
      ∀ i ∈ Icc 0 N, 0 < bino N r i := by
  sorry

theorem weighted_step {n m : ℕ} (j : Fin n) (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hp : LocalBound w) (F : Sample n m → ℝ) (nn : ∀ x, 0 ≤ F x)
    (same : preserves j F) (L R : ℕ) (c : ℝ)
    (marg : ∀ x, F x ≠ 0 → before j x = L ∧ after j x = R ∧
      (occupies j x : ℝ) = L + (R:ℝ) + 2*c)
    (l : ℕ) (lo : 0 ≤ c + l)
    (bottom : ∀ x, F x ≠ 0 → l ≤ tally (span j) x)
    (b g : ℕ → ℝ) (pos : ∀ k ∈ Icc l (min L R), 0 < b k)
    (recurrence : ∀ k, l ≤ k → k < min L R →
       b (k+1) * (2 * (k+1:ℝ) * (c+k+1)) = b k * ((L-k:ℝ)*(R-k:ℝ)))
    (mon : Monotone g)
    (bound : (∑ k ∈ Icc l (min L R), b k * g k) ≤ ∑ k ∈ Icc l (min L R), b k) :
    (∑ x, productLaw w x * F x * g (tally (span j) x)) ≤ ∑ x, productLaw w x * F x := by
  sorry

theorem within_stratum (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a) (hp : LocalBound w)
    (H : Sample n m → ℝ) (hn : ∀ x, 0 ≤ H x) (inv : ∀ j, preserves j H)
    (L R l : Fin n → ℕ) (c : Fin n → ℝ)
    (marg : ∀ j x, H x ≠ 0 → before j x = L j ∧ after j x = R j ∧
      (occupies j x : ℝ) = L j + (R j:ℝ) + 2*c j)
    (lo : ∀ j, 0 ≤ c j + l j)
    (bottom : ∀ j x, H x ≠ 0 → l j ≤ tally (span j) x)
    (b g : Fin n → ℕ → ℝ)
    (pos : ∀ j, ∀ k ∈ Icc (l j) (min (L j) (R j)), 0 < b j k)
    (recurrence : ∀ j k, l j ≤ k → k < min (L j) (R j) →
       b j (k+1) * (2 * (k+1:ℝ) * (c j+k+1)) = b j k * ((L j-k:ℝ)*(R j-k:ℝ)))
    (nn : ∀ j r, 0 ≤ g j r) (mon : ∀ j, Monotone (g j))
    (bound : ∀ j, (∑ k ∈ Icc (l j) (min (L j) (R j)), b j k * g j k) ≤
       ∑ k ∈ Icc (l j) (min (L j) (R j)), b j k) :
    (∑ x, productLaw w x * H x * ∏ j, g j (tally (span j) x)) ≤
      ∑ x, productLaw w x * H x := by
  sorry

theorem tail_calibration (a b : ℕ → ℝ) (L U : ℕ)
    (hn : ∀ i ∈ Icc L U, 0 ≤ a i) (hb : ∀ i ∈ Icc L U, 0 < b i)
    (adj : boundedRatio a b L U) (α : ℝ) (ha : 0 ≤ α)
    (T : Finset ℕ) (sub : T ⊆ Icc L U)
    (bad : ∀ i ∈ T, (∑ j ∈ Icc L U, if i ≤ j then b j else 0) ≤ α * ∑ j ∈ Icc L U, b j) :
    (∑ i ∈ T, a i) ≤ α * ∑ i ∈ Icc L U, a i := by
  sorry

theorem tilt_valid (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) (e : S.Nonempty)
    (pos : ∀ k ∈ S, 0 < b k) (hs : 1 ≤ s) :
    (∀ k, 0 ≤ normTilt S b s k) ∧ Monotone (normTilt S b s) ∧
    (∑ k ∈ S, b k * normTilt S b s k) = ∑ k ∈ S, b k := by
  sorry

theorem markov (X : Type) [Fintype X] (p F : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hf : ∀ x, 0 ≤ F x) (he : (∑ x, p x * F x) ≤ ∑ x, p x)
    (α : ℝ) (ha : 0 ≤ α) (lt : α < 1) (P : X → ℝ)
    (worst : ∀ x, min 1 (1 / F x) ≤ P x) (pos : ∀ x, 0 < F x) :
    (∑ x, if P x ≤ α then p x else 0) ≤ α * ∑ x, p x := by
  sorry

theorem optimum (step : Finset (Fin n) → Fin n → ℝ → ℝ) (start : ℝ)
    (mon : ∀ S i, Monotone (step S i))
    (V : Finset (Fin n) → ℝ) (init : V ∅ = start)
    (upper : ∀ S i, i ∉ S → step S i (V S) ≤ V (insert i S))
    (attain : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ i ∈ S, V S = step (S.erase i) i (V (S.erase i))) (T : Finset (Fin n)) :
    Walk step start T (V T) ∧ ∀ z, Walk step start T z → z ≤ V T := by
  sorry

theorem cut_identity (j : Fin n) (x : Sample n m) :
    2 * tally (span j) x + (tally (into j) x + tally (fromAt j) x) =
      before j x + after j x ∧
    occupies j x = tally (into j) x + tally (fromAt j) x + 2*tally (loopAt j) x := by
  sorry

theorem extreme (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (pos : ∀ i ∈ S, 0 < b i) (u : ℕ) (hu : ∀ i ∈ S, i ≤ u) :
    (∑ i ∈ S, b i * s^i) ≤ (∑ i ∈ S, b i) * s^u := by
  sorry

theorem union_bound (X I : Type) [Fintype X] [Fintype I] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (bad : I → X → Prop) (target : X → Prop)
    (cover : ∀ x, target x → ∃ i, bad i x) (r : I → ℝ)
    (test : ∀ i, (∑ x, if bad i x then p x else 0) ≤ r i) :
    (∑ x, if target x then p x else 0) ≤ ∑ i, r i := by
  sorry

theorem strata (X I : Type) [Fintype X] [Fintype I] (p : X → ℝ) (α : ℝ) (bad : X → Prop)
    (w : I → X → ℝ) (split : ∀ x, (∑ i, w i x) = 1)
    (each : ∀ i, (∑ x, if bad x then p x * w i x else 0) ≤ α * ∑ x, p x * w i x) :
    (∑ x, if bad x then p x else 0) ≤ α * ∑ x, p x := by
  sorry

theorem ordered_test (P : Mat n) (path : PathLimit P) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (L R N l : Fin n → ℕ) (c : Fin n → ℝ)
    (count : ∀ j, (N j : ℝ) = L j + (R j:ℝ) + 2*c j)
    (lo : ∀ j, 0 ≤ c j + l j) (least : ∀ j, 0 < l j → (l j:ℝ) < 1-c j)
    (range : ∀ j, l j ≤ min (L j) (R j)) (b : Fin n → ℕ → ℝ)
    (pos : ∀ j, ∀ k ∈ Icc (l j) (min (L j) (R j)), 0 < b j k)
    (recurrence : ∀ j k, l j ≤ k → k < min (L j) (R j) →
       b j (k+1) * (2 * (k+1:ℝ) * (c j+k+1)) = b j k * ((L j-k:ℝ)*(R j-k:ℝ)))
    (s α : ℝ) (hs : 1 ≤ s) (ha : 0 ≤ α) (lt : α < 1) (test : Sample n m → ℝ) :
    let H (x : Sample n m) : ℝ :=
      if ∀ j, before j x = L j ∧ after j x = R j ∧ occupies j x = N j then 1 else 0
    let g := fun j => normTilt (Icc (l j) (min (L j) (R j))) (b j) s
    let E (x : Sample n m) := ∏ j, g j (tally (span j) x)
    let p (x : Sample n m) := productLaw (edge (joint P v)) x * H x
    (∀ x, H x ≠ 0 → min 1 (1 / E x) ≤ test x) →
      (∑ x, if test x ≤ α then p x else 0) ≤ α * ∑ x, p x := by
  sorry

end PathAdequacyChallenge
