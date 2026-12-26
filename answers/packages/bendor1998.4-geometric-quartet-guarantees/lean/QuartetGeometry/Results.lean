module
public import QuartetGeometry.Defs
public section
namespace QuartetGeometry

/-- Component of `lem:cell`. XOR-shell permutation component; pair-distribution realization remains a manuscript argument. -/
theorem shell_translation {n : ℕ} (i j : Fin n) (hij : i < j)
    (q : Fin n → Bool) (hq : shell j q) :
    ∃ e : {p // shell i p} ≃ {p // shell i p},
      ∀ p, (e p).val = toggle p.val q := by
  have preserves : ∀ p, shell i p → shell i (toggle p q) := by
    intro p hp
    constructor
    · simp [toggle, hp.1, hq.2 i hij]
    · intro k hki
      simp [toggle, hp.2 k hki, hq.2 k (lt_trans hki hij)]
  have involution : ∀ p, toggle (toggle p q) q = p := by
    intro p
    funext t
    change Bool.xor (Bool.xor (p t) (q t)) (q t) = p t
    cases p t <;> cases q t <;> rfl
  refine ⟨{ toFun := fun p => ⟨toggle p.val q, preserves _ p.property⟩
            invFun := fun p => ⟨toggle p.val q, preserves _ p.property⟩
            left_inv := fun p => Subtype.ext (involution p.val)
            right_inv := fun p => Subtype.ext (involution p.val) }, fun _ => rfl⟩

/-- Component of `lem:zero`. Scalar boundary-mixture identities. -/
theorem boundary_mixtures (a b c : ℝ) :
    (2 * coeff c a b + coeff b a c) / 3 = c-a ∧
    (2 * coeff b a c + coeff a b c) / 3 = b-c := by
  unfold coeff
  constructor <;> ring

/-- Component of `lem:zero`. Scalar telescoping identity. -/
theorem telescoping (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, delta f i = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold delta
    ring

/-- Component of `lem:zero`. Scalar coefficient cancellation; the profile and its tree realization are manuscript arguments. -/
theorem zero_coefficients (d : ℕ → ℕ → ℝ) (k : ℕ) :
    interior k d + boundary k d = 0 := by
  have hrow : ∀ i, (∑ j ∈ Finset.range k, (d i (j+1)-d i j)) = d i k - d i 0 :=
    fun i => telescoping (d i) k
  have hcol : ∀ j, (∑ i ∈ Finset.range k, (d (i+1) j-d i j)) = d k j - d 0 j :=
    fun j => telescoping (fun i => d i j) k
  have point : ∀ i j, coeff (d (i+1) j) (d i (j+1)) (d i j) =
      2*(d (i+1) j-d i j) - (d i (j+1)-d i j) := by
    intros
    unfold coeff
    ring
  have hsum : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (d (i+1) j-d i j)) =
      ∑ j ∈ Finset.range k, (d k j-d 0 j) := by
    rw [Finset.sum_comm]
    simp_rw [hcol]
  have row : ∀ i, (∑ j ∈ Finset.range k, coeff (d (i+1) j) (d i (j+1)) (d i j)) =
      2*(∑ j ∈ Finset.range k, (d (i+1) j-d i j)) - (d i k-d i 0) := by
    intro i
    simp_rw [point]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
  unfold interior boundary
  simp_rw [row]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Component of `lem:lift`. Full residue-fiber equivalence; unit four-set realization remains a manuscript argument. -/
theorem color_fiber {G : Type*} [AddCommGroup G] (s : G) :
    Nonempty ((G × G × G) ≃ {q : Colors G // colorSum q = s}) := by
  refine ⟨{ toFun := fun t => ⟨⟨t.1,t.2.1,t.2.2,s-t.1-t.2.1-t.2.2⟩, ?_⟩
            invFun := fun q => (q.val.a,q.val.b,q.val.c)
            left_inv := ?_
            right_inv := ?_ }⟩
  · simp only [colorSum]
    abel
  · rintro ⟨a,b,c⟩
    rfl
  · rintro ⟨⟨a,b,c,d⟩, h⟩
    apply Subtype.ext
    simp only [colorSum] at h
    change (⟨a,b,c,s-a-b-c⟩ : Colors G) = ⟨a,b,c,d⟩
    suffices hs : s-a-b-c = d by rw [hs]
    rw [← h]
    abel

/-- Component of `lem:lift`. Fixed-pair residue-fiber equivalence. -/
theorem fixed_pair_fiber {G : Type*} [AddCommGroup G] (a b s : G) :
    Nonempty (G ≃ {p : G × G // a + b + p.1 + p.2 = s}) := by
  refine ⟨{ toFun := fun c => ⟨(c,s-a-b-c), ?_⟩
            invFun := fun p => p.val.1
            left_inv := fun _ => rfl
            right_inv := ?_ }⟩
  · change a+b+c+(s-a-b-c) = s
    rw [sub_sub, sub_sub, add_comm, add_assoc, sub_add_cancel]
  · rintro ⟨⟨c,d⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change s-a-b-c = d
      change a+b+c+d = s at h
      rw [← h]
      abel

/-- Component of `lem:zero`. Scalar witness-score identities. -/
theorem witness_scores (k : ℝ) :
    xScore k = k^2 + k*(1/3) ∧
    yScore k = (2*k)/3 + (2*k)/3 ∧
    total k = k^2+2*k+k := by
  unfold xScore yScore total
  constructor
  · ring
  constructor <;> ring

/-- Component of `thm:main`. Scalar ratio identities; this is not the full estimator theorem. -/
theorem ratio_identities (k : ℝ) (hk : 0 < k) :
    yScore k / xScore k = 4/(3*k+1) ∧
    total k / (3*xScore k) = (k+3)/(3*k+1) := by
  have hx : 0 < k^2+k/3 := by positivity
  have hp : 0 < 3*k+1 := by positivity
  unfold xScore yScore total
  constructor <;> field_simp

/-- Component of `thm:main`. Scalar deterministic limiting threshold; tree packing remains a manuscript argument. -/
theorem deterministic_limit (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, 0 < k ∧ yScore k / xScore k < e := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4/e)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity : 0 < 4/e) hk
  have hke : 4 < (k : ℝ)*e := (div_lt_iff₀ he).mp hk
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  rw [(ratio_identities k hkpos).1]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_pos he hkpos]

/-- Component of `thm:main`. Scalar randomized limiting threshold; label averaging remains a manuscript argument. -/
theorem random_limit (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, 0 < k ∧ total k / (3*xScore k) < 1/3 + e := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3/e)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity : 0 < 3/e) hk
  have hke : 3 < (k : ℝ)*e := (div_lt_iff₀ he).mp hk
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  rw [(ratio_identities k hkpos).2]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

/-- Component of `thm:main`. Packing ratio arithmetic conditional on the actual score bounds, not a tree packing theorem. -/
theorem packing_bound (t y x r w score opt : ℝ)
    (ht : 0 < t) (hx : 0 < x) (hs : 0 ≤ score)
    (bad : score ≤ t*y + r*w) (good : t*x ≤ opt) :
    score/opt ≤ y/x + r*w/(t*x) := by
  have pos : 0 < t*x := mul_pos ht hx
  have step := div_le_div_of_nonneg_left hs pos good
  calc
    score/opt ≤ score/(t*x) := step
    _ ≤ (t*y+r*w)/(t*x) := div_le_div_of_nonneg_right bad pos.le
    _ = _ := by field_simp

/-- Component of `prop:sdp`. Local scalar deficit component of the following recovery discussion. -/
theorem local_deficit (ab cd ac ad bc bd : ℝ) :
    4-localObjective ab cd ac ad bc bd =
      ((2-2*ab)+(2-2*cd))/2+
      ((2+2*ac)+(2+2*ad)+(2+2*bc)+(2+2*bd))/4 := by
  unfold localObjective
  ring

/-- Component of `prop:sdp`. Scalar crossed-placement value, correcting the source prose against its displayed formula. -/
theorem crossed_placement :
    localObjective (-1) (-1) 1 (-1) (-1) 1 = -2 := by
  norm_num [localObjective]

/-- Component of `prop:sdp`. Scalar strict centroid-separation threshold; spectral and clustering proofs remain manuscript arguments. -/
theorem rounding_separation (eta : ℝ) (small : eta < 4/3) :
    eta < 4*(1-eta/2) := by linarith

end QuartetGeometry
