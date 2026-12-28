module
public import NeighbourWalk.Markov
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology

private theorem exp_sum_unique (S : Finset ℝ) (c : ℝ → ℝ) (B : ℝ)
    (zero : ∀ t > B, (∑ a ∈ S, c a * Real.exp (-a*t)) = 0) :
    ∀ a ∈ S, c a = 0 := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro b hb
  let a := S.min' ⟨b, hb⟩
  have ha : a ∈ S := S.min'_mem _
  have ha' (x : ℝ) (hx : x ∈ S.erase a) : a < x :=
    lt_of_le_of_ne (S.min'_le x (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx).symm
  have scaled (t : ℝ) (ht : B < t) :
      (∑ x ∈ S, c x * Real.exp ((a-x)*t)) = 0 := by
    rw [← mul_zero (Real.exp (a*t)), ← zero t ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm (Real.exp (a*t)) (c x), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hTail : Tendsto (fun t : ℝ => ∑ x ∈ S.erase a, c x * Real.exp ((a-x)*t)) atTop (𝓝 0) := by
    have hterms (x : ℝ) (hx : x ∈ S.erase a) :
        Tendsto (fun t : ℝ => c x * Real.exp ((a-x)*t)) atTop (𝓝 0) := by
      have hmono : Tendsto (fun t : ℝ => (a-x)*t) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (sub_neg.mpr (ha' x hx))).mpr tendsto_id
      simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hmono).const_mul (c x)
    simpa using tendsto_finsetSum (S.erase a) hterms
  have lim : Tendsto (fun t : ℝ => c a + ∑ x ∈ S.erase a, c x * Real.exp ((a-x)*t))
      atTop (𝓝 (c a)) := by
    simpa only [add_zero] using hTail.const_add (c a)
  have ez : (fun t : ℝ => c a + ∑ x ∈ S.erase a, c x * Real.exp ((a-x)*t)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop B] with t ht
    have split := Finset.sum_erase_add S (fun x => c x * Real.exp ((a-x)*t)) ha
    rw [sub_self, zero_mul, Real.exp_zero, mul_one, scaled t ht] at split
    rwa [add_comm]
  have ca : c a = 0 := tendsto_nhds_unique lim (tendsto_const_nhds.congr' ez.symm)
  by_cases he : b = a
  · simpa only [he] using ca
  · apply ih (S.erase a) (Finset.erase_ssubset ha) _ b (Finset.mem_erase.mpr ⟨he, hb⟩)
    intro t ht
    have split := Finset.sum_erase_add S (fun x => c x * Real.exp (-x*t)) ha
    simp only [ca, zero_mul, add_zero] at split
    exact split.trans (zero t ht)

private def spectralFrequencies {s : ℕ} (S : Spectrum s) : Finset ℝ :=
  (S.values ×ˢ S.values).image (fun p : ℝ × ℝ => p.1+p.2)

private def spectralMoment {s : ℕ} (R : M s) (x y : ℝ) : ℝ :=
  (∑ h, ∑ i, heat R 1 x h i * (heat R 1 y h i)^2)/(s:ℝ)

private theorem coeff_support {s : ℕ} (S : Spectrum s) (x y : ℝ)
    (hout : x ∉ S.values ∨ y ∉ spectralFrequencies S) : S.coeff x y = 0 := by
  unfold Spectrum.coeff
  rcases hout with hx | hy
  · simp [hx]
  · split
    · apply div_eq_zero_iff.mpr
      left
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      apply ite_eq_right
      intro h
      apply hy
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩, h⟩
    · rfl

private theorem spectral_expand {s : ℕ} (R : M s) (S : Spectrum s)
    (hRep : S.represents R) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spectralMoment R x y =
      ∑ u ∈ S.values, ∑ v ∈ spectralFrequencies S,
        S.coeff u v * Real.exp (-u*x) * Real.exp (-v*y) := by
  have entry (v : ℝ) (hv : 0 ≤ v) (i j : Fin s) :
      heat R 1 v i j = ∑ a ∈ S.values, Real.exp (-a*v)*S.proj a i j := by
    rw [hRep v hv, Matrix.sum_apply]
    rfl
  have inner (u : ℝ) (hu : u ∈ S.values) :
      (∑ a ∈ S.values, ∑ b ∈ S.values,
         ((∑ h : Fin s, ∑ i : Fin s, S.proj u h i * S.proj a h i * S.proj b h i)/(s:ℝ)) *
           Real.exp (-u*x)*Real.exp (-(a+b)*y)) =
      ∑ v ∈ spectralFrequencies S, S.coeff u v * Real.exp (-u*x)*Real.exp (-v*y) := by
    let V := S.values ×ˢ S.values
    let freq (p : ℝ × ℝ) := p.1 + p.2
    let W (p : ℝ × ℝ) := (∑ h : Fin s, ∑ i : Fin s, S.proj u h i * S.proj p.1 h i * S.proj p.2 h i)
    let f (p : ℝ × ℝ) := (W p / (s:ℝ)) * Real.exp (-u*x)*Real.exp (-freq p*y)
    change (∑ a ∈ S.values, ∑ b ∈ S.values, f (a,b)) = _
    rw [← Finset.sum_product]
    have regroup :
        (∑ p ∈ V, (W p / (s:ℝ)) * Real.exp (-u*x)*Real.exp (-freq p*y)) =
          ∑ v ∈ V.image freq, ∑ p ∈ V with freq p = v,
            (W p / (s:ℝ)) * Real.exp (-u*x)*Real.exp (-freq p*y) :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem freq hp) _).symm
    change _ = ∑ v ∈ V.image freq, _
    rw [regroup]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hf : S.coeff u v =
        (∑ p ∈ V with freq p = v, W p) / (s:ℝ) := by
      unfold Spectrum.coeff
      rw [ite_eq_left hu, Finset.sum_filter]
      congr 1
      change (∑ a ∈ S.values, ∑ b ∈ S.values, (fun p : ℝ × ℝ =>
        if freq p = v then W p else 0) (a,b)) = _
      exact (Finset.sum_product (s := S.values) (t := S.values)
        (fun p : ℝ × ℝ => if freq p = v then W p else 0)).symm
    rw [hf, Finset.sum_div]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have term (h i : Fin s) :
      heat R 1 x h i * (heat R 1 y h i)^2 =
        ∑ u ∈ S.values, ∑ a ∈ S.values, ∑ b ∈ S.values,
          S.proj u h i * S.proj a h i * S.proj b h i *
            Real.exp (-u*x) * Real.exp (-(a+b)*y) := by
    simp_rw [entry x hx, entry y hy, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [show -(a+b)*y = -a*y + (-b*y) by ring, Real.exp_add]
    ring
  unfold spectralMoment
  simp_rw [term, Finset.sum_div]
  conv_lhs =>
    enter [2,h]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← inner u hu]
  simp_rw [Finset.sum_div, Finset.sum_mul]
  conv_lhs =>
    enter [2,h]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2,h]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem spectral_expand_on {s : ℕ} (R : M s) (S : Spectrum s)
    (hRep : S.represents R) (A B : Finset ℝ) (hA : S.values ⊆ A) (hB : spectralFrequencies S ⊆ B)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spectralMoment R x y =
      ∑ u ∈ A, ∑ v ∈ B, S.coeff u v * Real.exp (-u*x) * Real.exp (-v*y) := by
  rw [spectral_expand R S hRep x y hx hy]
  trans ∑ u ∈ S.values, ∑ v ∈ B, S.coeff u v * Real.exp (-u*x) * Real.exp (-v*y)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_subset hB fun v _ hv => ?_
    rw [coeff_support S u v (Or.inr hv), zero_mul, zero_mul]
  · refine Finset.sum_subset hA fun u _ hu => Finset.sum_eq_zero fun v _ => ?_
    rw [coeff_support S u v (Or.inl hu), zero_mul, zero_mul]

private theorem heat_symmetric {s : ℕ} {R : M s} (hr : R.transpose = R) (v : ℝ) :
    (heat R 1 v).transpose = heat R 1 v := by
  unfold heat
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hr]

private theorem uniform_law {s : ℕ} (hs : 0<s) : rootLaw (uniform s) := by
  have hcast : (0:ℝ) < s := by exact_mod_cast hs
  exact ⟨fun _ => inv_nonneg.mpr hcast.le, by simp [uniform, hcast.ne']⟩

private theorem uniform_joint {s : ℕ} (U K L : M s) :
    joint (uniform s) U K L =
      (∑ h, ∑ i, (U.transpose*L) h i * (K h i)^2)/(s:ℝ) := by
  unfold joint uniform
  simp_rw [div_eq_mul_inv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem spectral_pair {s : ℕ} (R : M s) (hr : R.transpose=R) (t : ℝ) :
    (∑ h, ∑ i, (heat R 1 t h i)^2)/(s:ℝ) = spectralMoment R (t+t) 0 := by
  have hz : heat R 1 0 = 1 := by simp [heat, NormedSpace.exp_zero]
  unfold spectralMoment
  rw [hz, ← heat_add]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show (∑ i, (heat R 1 t * heat R 1 t) h i * ((1:M s) h i)^2) =
      (heat R 1 t * heat R 1 t) h h by
        simp_rw [Matrix.one_apply, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero]
        simp]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hEq := congrFun (congrFun (heat_symmetric hr t) h) i
  change heat R 1 t i h = heat R 1 t h i at hEq
  rw [hEq, sq]

private theorem spectral_cells {s : ℕ} (hs : 0<s) (R : M s) (hr : stochastic R)
    (sr : R.transpose=R) (T t : ℝ) (ht : 0<t) (hT : t<T) :
    walkCells R (uniform s) 1 T t =
      fromMoments (spectralMoment R (t+t) 0) (spectralMoment R (T+T) 0)
        (spectralMoment R (2*T-t) t) := by
  let U := heat R 1 (T-t)
  let K := heat R 1 t
  let L := heat R 1 T
  have sem : U*K=L := by dsimp [U,K,L]; rw [heat_add, sub_add_cancel]
  have ht' : 0<T := ht.trans hT
  have hU := heat_stochastic R hr 1 (T-t) (mul_nonneg zero_le_one (sub_nonneg.mpr hT.le))
  have hK := heat_stochastic R hr 1 t (mul_nonneg zero_le_one ht.le)
  have cU (h : Fin s) : ∑ a, U a h = 1 := by
    have sy := congrFun (congrFun (heat_symmetric sr (T-t)) h)
    change ∀ a, U a h = U h a at sy
    simp_rw [sy]
    exact (hU h).2
  change cells (uniform s) U K L = _
  rw [← sem, all_cells _ U K (uniform_law hs) hU hK, sem]
  have mH : sister (uniform s) U K = spectralMoment R (t+t) 0 := by
    rw [← spectral_pair R sr]
    unfold sister uniform
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cU, one_mul]
    ring
  have mD : cross (uniform s) L = spectralMoment R (T+T) 0 := by
    rw [← spectral_pair R sr]
    unfold cross uniform
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  have mJ : joint (uniform s) U K L = spectralMoment R (2*T-t) t := by
    rw [uniform_joint]
    unfold spectralMoment
    have hprod : U.transpose * L = heat R 1 (2*T-t) := by
      unfold U L
      rw [heat_symmetric sr, heat_add]
      congr 1
      ring
    rw [hprod]
  rw [mH, mD, mJ]

theorem spectral_equivalence {s q : ℕ} (hs : 0<s) (hq : 0<q) (R : M s) (B : M q)
    (hr : stochastic R) (hb : stochastic B) (sr : R.transpose=R) (sb : B.transpose=B)
    (X : Spectrum s) (Y : Spectrum q) (ex : X.represents R) (ey : Y.represents B) :
    (∀ T t : ℝ,0<t → t<T → walkCells R (uniform s) 1 T t=walkCells B (uniform q) 1 T t)
      ↔ ∀ x y,X.coeff x y=Y.coeff x y := by
  let A := X.values ∪ Y.values
  let F := spectralFrequencies X ∪ spectralFrequencies Y
  have expandX := spectral_expand_on R X ex A F Finset.subset_union_left Finset.subset_union_left
  have expandY := spectral_expand_on B Y ey A F Finset.subset_union_right Finset.subset_union_right
  constructor
  · intro same
    have eq (x y : ℝ) (hy : 0 < y) (hx : y < x) :
        spectralMoment R x y = spectralMoment B x y := by
      let T := (x+y)/2
      have ht : y < T := by dsimp [T]; linarith
      have ages := same T y hy ht
      rw [spectral_cells hs R hr sr T y hy ht, spectral_cells hq B hb sb T y hy ht] at ages
      have f := congrFun ages (4 : Fin 5)
      change spectralMoment R (2*T-y) y = spectralMoment B (2*T-y) y at f
      rwa [show 2*T-y=x by dsimp [T]; ring] at f
    have eqsum (y : ℝ) (hy : 0 < y) :
        ∀ u ∈ A, ∑ v ∈ F, (X.coeff u v-Y.coeff u v)*Real.exp (-v*y) = 0 := by
      apply exp_sum_unique A _ y
      intro x hx
      have e := eq x y hy hx
      rw [expandX x y (hy.trans hx).le hy.le, expandY x y (hy.trans hx).le hy.le] at e
      simp_rw [Finset.sum_mul, sub_mul]
      simp_rw [show ∀ u v, X.coeff u v * Real.exp (-v*y) * Real.exp (-u*x) =
          X.coeff u v * Real.exp (-u*x) * Real.exp (-v*y) by intros; ring,
        show ∀ u v, Y.coeff u v * Real.exp (-v*y) * Real.exp (-u*x) =
          Y.coeff u v * Real.exp (-u*x) * Real.exp (-v*y) by intros; ring]
      simp_rw [Finset.sum_sub_distrib]
      rw [e, sub_self]
    intro u v
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ F
      · apply sub_eq_zero.mp
        exact exp_sum_unique F (fun v => X.coeff u v-Y.coeff u v) 0
          (fun y hy => eqsum y hy u hu) v hv
      · rw [coeff_support X u v (Or.inr fun h => hv (Finset.mem_union_left _ h)),
          coeff_support Y u v (Or.inr fun h => hv (Finset.mem_union_right _ h))]
    · rw [coeff_support X u v (Or.inl fun h => hu (Finset.mem_union_left _ h)),
        coeff_support Y u v (Or.inl fun h => hu (Finset.mem_union_right _ h))]
  · intro same T t ht hT
    have eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        spectralMoment R x y = spectralMoment B x y := by
      rw [expandX x y hx hy, expandY x y hx hy]
      simp only [same]
    rw [spectral_cells hs R hr sr T t ht hT, spectral_cells hq B hb sb T t ht hT,
      eq (t+t) 0 (by linarith) le_rfl, eq (T+T) 0 (by linarith) le_rfl,
      eq (2*T-t) t (by linarith) ht.le]

end NeighbourWalk
