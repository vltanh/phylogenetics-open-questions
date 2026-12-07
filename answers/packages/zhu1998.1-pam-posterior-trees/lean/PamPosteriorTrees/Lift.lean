module

public import PamPosteriorTrees.Conditioning
public import PamPosteriorTrees.Quartet

public section

open scoped BigOperators Classical

namespace PamPosteriorTrees

private noncomputable def kernel {K : Type*} [Fintype K] (val : K → ℝ) (X : Fin 3 → K → K → ℝ)
    (z : Fin 3 → ℝ) (i : Fin 3) (a : Bool → K) : ℝ :=
  if val (a false) + val (a true) = z i then X i (a false) (a true) / blockMass val (X i) (z i) else 0

private noncomputable def productMass {K : Type*} [Fintype K]
    (val : K → ℝ) (X : Fin 3 → K → K → ℝ) (z : Fin 3 → ℝ) (x : QState K) : ℝ :=
  ∏ i, kernel val X z i (x i)

private theorem product_zero {K : Type*} [Fintype K] (val : K → ℝ)
    (X : Fin 3 → K → K → ℝ) (z : Fin 3 → ℝ) (x : QState K) (h : blockSums val x ≠ z) :
    productMass val X z x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, blockSums val x i ≠ z i := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    change kernel val X z i (x i) = 0
    have hn : val (x i false) + val (x i true) ≠ z i := hi
    simp [kernel, hn])

private theorem positive_denominator {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (h : Reduced val p X Y) (z : Fin 3 → ℝ) (hz : 0 < Y z) (i : Fin 3) :
    0 < blockMass val (X i) (z i) := by
  rw [h.2.2.2.2.2.2 i (z i)]
  unfold sumMarginal
  apply Finset.sum_pos' (fun v _ => h.2.2.2.1 v)
  exact ⟨z, Finset.mem_filter.mpr ⟨(h.2.2.2.2.1 z hz).1, rfl⟩, hz⟩

private theorem kernel_sum {K : Type*} [Fintype K] (val : K → ℝ)
    (X : Fin 3 → K → K → ℝ) (z : Fin 3 → ℝ) (i : Fin 3)
    (h : 0 < blockMass val (X i) (z i)) : (∑ a, kernel val X z i a) = 1 := by
  classical
  calc
    _ = ∑ a : K × K, if val a.1 + val a.2 = z i
          then X i a.1 a.2 / blockMass val (X i) (z i) else 0 :=
      (Equiv.boolArrowEquivProd K).sum_comp _
    _ = 1 := normalized_block_mass val (X i) (z i) h

private theorem product_sum {K : Type*} [Fintype K] (val : K → ℝ)
    (X : Fin 3 → K → K → ℝ) (z : Fin 3 → ℝ)
    (h : ∀ i, 0 < blockMass val (X i) (z i)) : (∑ x, productMass val X z x) = 1 := by
  classical
  unfold productMass
  rw [← Fintype.prod_sum]
  simp [kernel_sum val X z _ (h _)]

private theorem product_slice {K : Type*} [Fintype K] (val : K → ℝ)
    (X : Fin 3 → K → K → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) (a : Bool → K)
    (h : ∀ j, 0 < blockMass val (X j) (z j)) :
    (∑ x ∈ Finset.univ.filter (fun x : QState K => x i = a), productMass val X z x) =
      kernel val X z i a := by
  classical
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (normalized_product_marginal (kernel val X z)
    (fun j => kernel_sum val X z j (h j)) i a)
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro x _
  by_cases he : x i = a <;> simp [he, productMass]

private noncomputable def mix {K : Type*} [Fintype K] (val : K → ℝ) (X : Fin 3 → K → K → ℝ)
    (Y : (Fin 3 → ℝ) → ℝ) (x : QState K) : ℝ :=
  ∑ z ∈ sumStates val, Y z * productMass val X z x

private theorem push_product {K : Type*} [Fintype K] (val : K → ℝ)
    (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (hY : 0 < Y z → z ∈ sumStates val)
    (hYnonneg : 0 ≤ Y z)
    (hden : 0 < Y z → ∀ i, 0 < blockMass val (X i) (z i)) :
    sumPush val (mix val X Y) z = Y z := by
  classical
  unfold sumPush mix
  rw [Finset.sum_comm]
  calc
    _ = ∑ z' ∈ sumStates val, if z' = z then Y z else 0 := by
      apply Finset.sum_congr rfl
      intro z' hz'
      by_cases he : z' = z
      · subst z'
        simp only [ite_true, ← Finset.mul_sum]
        by_cases hp : 0 < Y z
        · have hfull := product_sum val X z (hden hp)
          have hrestrict : (∑ x ∈ Finset.univ.filter (fun x => blockSums val x = z), productMass val X z x) = 1 := by
            rw [← hfull, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : blockSums val x = z
            · simp [hx]
            · simp [hx, product_zero val X z x hx]
          rw [hrestrict, mul_one]
        · simp [le_antisymm (le_of_not_gt hp) hYnonneg]
      · rw [ite_eq_right he]
        apply Finset.sum_eq_zero
        intro x hx
        have hxz := (Finset.mem_filter.mp hx).2
        rw [product_zero val X z' x (by rwa [hxz, ne_comm]), mul_zero]
    _ = _ := by
      by_cases hpos : 0 < Y z
      · simp [hY hpos]
      · simp [le_antisymm (le_of_not_gt hpos) hYnonneg]

private theorem pushed_splits {K : Type*} [Fintype K] (val : K → ℝ)
    (q : QState K → ℝ) (s : Option (Fin 3)) :
    splitMass val q s = splitFromSums val (sumPush val q) s := by
  classical
  unfold splitMass splitFromSums sumPush
  symm
  have hmap (x : QState K)
      (hx : x ∈ Finset.univ.filter (fun x => hasSplit (blockSums val x) s)) :
      blockSums val x ∈ (sumStates val).filter (fun z => hasSplit z s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap q]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => ⟨hx ▸ (Finset.mem_filter.mp hz).2, hx⟩, And.right⟩

private theorem mix_mass {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (h : Reduced val p X Y) : MassLaw (mix val X Y) := by
  classical
  constructor
  · intro x
    unfold mix productMass kernel
    apply Finset.sum_nonneg
    intro z _
    apply mul_nonneg (h.2.2.2.1 z)
    apply Finset.prod_nonneg
    intro i _
    split
    · exact div_nonneg (h.1 i _ _) (Finset.sum_nonneg fun _ _ => h.1 i _ _)
    · exact le_rfl
  · unfold mix
    rw [Finset.sum_comm]
    calc
      _ = ∑ z ∈ sumStates val, Y z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.mul_sum]
        by_cases hz : 0 < Y z
        · rw [product_sum val X z (positive_denominator val p X Y h z hz), mul_one]
        · rw [le_antisymm (le_of_not_gt hz) (h.2.2.2.1 z), zero_mul]
      _ = 1 := h.2.2.2.2.2.1

private theorem mix_block_slice {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (h : Reduced val p X Y) (i : Fin 3) (b : Bool → K) :
    (∑ x ∈ Finset.univ.filter (fun x : QState K => x i = b), mix val X Y x) =
      X i (b false) (b true) := by
  classical
  unfold mix
  rw [Finset.sum_comm]
  let t := val (b false) + val (b true)
  let a := X i (b false) (b true)
  let mass := blockMass val (X i) t
  have hmass : a ≤ mass := by
    unfold mass blockMass
    have hb : (b false, b true) ∈ (Finset.univ : Finset (K × K)).filter
        (fun ab => val ab.1 + val ab.2 = t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Finset.single_le_sum (f := fun ab : K × K => X i ab.1 ab.2)
      (fun ab _ => h.1 i ab.1 ab.2) hb
  have hs : (∑ z ∈ (sumStates val).filter (fun z => z i = t), Y z) = mass :=
    (h.2.2.2.2.2.2 i t).symm
  calc
    _ = ∑ z ∈ sumStates val, Y z * kernel val X z i b := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum]
      by_cases hz : 0 < Y z
      · rw [product_slice val X z i b (positive_denominator val p X Y h z hz)]
      · simp [le_antisymm (le_of_not_gt hz) (h.2.2.2.1 z)]
    _ = (∑ z ∈ (sumStates val).filter (fun z => z i = t), Y z) * (a / mass) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z i = t
      · simp [kernel, t, a, mass, hz]
      · have hn : ¬ val (b false) + val (b true) = z i := by
          change ¬ t = z i
          exact Ne.symm hz
        simp [kernel, hz, hn]
    _ = _ := by
      change _ = a
      rw [hs]
      by_cases hm : mass = 0
      · have ha : a = 0 := le_antisymm (hm ▸ hmass) (h.1 i _ _)
        rw [hm, ha, zero_mul]
      · field_simp

private theorem slice_projection {K : Type*} [Fintype K] (q : QState K → ℝ)
    (i : Fin 3) (side : Bool) (a : K) :
    quartetMarginal q i side a = ∑ b ∈ Finset.univ.filter (fun b : Bool → K => b side = a),
      ∑ x ∈ Finset.univ.filter (fun x : QState K => x i = b), q x := by
  classical
  unfold quartetMarginal
  have hmap (x : QState K) (hx : x ∈ Finset.univ.filter (fun x => x i side = a)) :
      x i ∈ Finset.univ.filter (fun b => b side = a) := by simpa using hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap q]
  apply Finset.sum_congr (Finset.ext fun b => by simp)
  intro b hb
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  have hba := (Finset.mem_filter.mp hb).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hx => ⟨by rw [hx, hba], hx⟩⟩

private theorem mix_marginal {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (h : Reduced val p X Y) : quartetMarginal (mix val X Y) = p := by
  classical
  funext i side a
  rw [slice_projection]
  simp_rw [mix_block_slice val p X Y h i]
  rw [Finset.sum_filter]
  cases side
  · calc
      _ = ∑ ab : K × K, if ab.1 = a then X i ab.1 ab.2 else 0 :=
        (Equiv.boolArrowEquivProd K).sum_comp _
      _ = ∑ b, X i a b := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp
      _ = _ := h.2.1 i a
  · calc
      _ = ∑ ab : K × K, if ab.2 = a then X i ab.1 ab.2 else 0 :=
        (Equiv.boolArrowEquivProd K).sum_comp _
      _ = ∑ b, X i b a := by
        rw [Fintype.sum_prod_type]
        simp
      _ = _ := h.2.2.1 i a

private theorem mix_four_point {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ)
    (h : Reduced val p X Y) (x : QState K) (hx : 0 < mix val X Y x) :
    fourPoint (blockSums val x) := by
  classical
  have hpos : 0 < Y (blockSums val x) := by
    by_contra! hn
    have hz := le_antisymm hn (h.2.2.2.1 (blockSums val x))
    have hh : mix val X Y x = 0 := by
      unfold mix
      apply Finset.sum_eq_zero
      intro z _
      by_cases he : blockSums val x = z
      · simp [← he, hz]
      · simp [product_zero val X z x he]
    exact hx.ne' hh
  exact (h.2.2.2.2.1 _ hpos).2

theorem sum_law_realization {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ) (h : Reduced val p X Y) :
    ∃ q, Joint p q ∧ (∀ x, 0 < q x → fourPoint (blockSums val x)) ∧
        sumPush val q = Y ∧ ∀ s, splitMass val q s = splitFromSums val Y s := by
  refine ⟨mix val X Y, ⟨mix_mass val p X Y h, mix_marginal val p X Y h⟩,
    mix_four_point val p X Y h, ?_, ?_⟩
  · funext z
    exact push_product val X Y z (fun hz => (h.2.2.2.2.1 z hz).1) (h.2.2.2.1 z)
      (positive_denominator val p X Y h z)
  · intro s
    rw [pushed_splits]
    congr 1
    funext z
    exact push_product val X Y z (fun hz => (h.2.2.2.2.1 z hz).1) (h.2.2.2.1 z)
      (positive_denominator val p X Y h z)

private noncomputable def projected {K : Type*} [Fintype K]
    (q : QState K → ℝ) (i : Fin 3) (a b : K) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x i = (Equiv.boolArrowEquivProd K).symm (a, b)), q x

private theorem projected_slice {K : Type*} [Fintype K] (q : QState K → ℝ)
    (i : Fin 3) (b : Bool → K) :
    projected q i (b false) (b true) =
      ∑ x ∈ Finset.univ.filter (fun x : QState K => x i = b), q x := by
  classical
  unfold projected
  have he := (Equiv.boolArrowEquivProd K).symm_apply_apply b
  rw [show (b false, b true) = (Equiv.boolArrowEquivProd K) b by rfl, he]

private theorem projected_marginals {K : Type*} [Fintype K] (q : QState K → ℝ)
    (i : Fin 3) (a : K) :
    (∑ b, projected q i a b) = quartetMarginal q i false a ∧
      (∑ b, projected q i b a) = quartetMarginal q i true a := by
  classical
  have one (side : Bool) :
      quartetMarginal q i side a =
        ∑ ab : K × K, if (if side then ab.2 else ab.1) = a then projected q i ab.1 ab.2 else 0 := by
    rw [slice_projection, Finset.sum_filter]
    simp_rw [← projected_slice]
    let f : K × K → ℝ := fun ab => if (if side then ab.2 else ab.1) = a then projected q i ab.1 ab.2 else 0
    convert (Equiv.boolArrowEquivProd K).sum_comp f using 1
    cases side <;> (apply Finset.sum_congr (Finset.ext fun _ => by simp); intro b _; rfl)
  constructor
  · rw [one false, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  · rw [one true, Fintype.sum_prod_type]
    simp

private theorem projected_total {K : Type*} [Fintype K] (val : K → ℝ)
    (q : QState K → ℝ) (i : Fin 3) (t : ℝ) :
    blockMass val (projected q i) t =
      ∑ x ∈ Finset.univ.filter (fun x => blockSums val x i = t), q x := by
  classical
  unfold blockMass
  let g (x : QState K) := (Equiv.boolArrowEquivProd K) (x i)
  have hm (x : QState K) (hx : x ∈ Finset.univ.filter (fun x => blockSums val x i = t)) :
      g x ∈ Finset.univ.filter (fun ab : K × K => val ab.1 + val ab.2 = t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm q]
  apply Finset.sum_congr rfl
  intro ab hab
  have ht := (Finset.mem_filter.mp hab).2
  unfold projected
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have he : g x = ab := (Equiv.boolArrowEquivProd K).eq_symm_apply.mp hx
    exact ⟨(show val (g x).1 + val (g x).2 = t by rwa [he]), he⟩
  · exact fun hx => (Equiv.boolArrowEquivProd K).eq_symm_apply.mpr hx.2

private theorem sumPush_total {K : Type*} [Fintype K] (val : K → ℝ)
    (q : QState K → ℝ) (i : Fin 3) (t : ℝ) :
    sumMarginal val (sumPush val q) i t =
      ∑ x ∈ Finset.univ.filter (fun x => blockSums val x i = t), q x := by
  classical
  unfold sumMarginal sumPush
  have hm (x : QState K) (hx : x ∈ Finset.univ.filter (fun x => blockSums val x i = t)) :
      blockSums val x ∈ (sumStates val).filter (fun z => z i = t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm q]
  apply Finset.sum_congr rfl
  intro z hz
  have he := (Finset.mem_filter.mp hz).2
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => ⟨hx ▸ he, hx⟩, And.right⟩

private theorem projected_reduced {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (q : QState K → ℝ)
    (hq : Joint p q) (hfour : ∀ x, 0 < q x → fourPoint (blockSums val x)) :
    Reduced val p (projected q) (sumPush val q) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b
    exact Finset.sum_nonneg fun _ _ => hq.1.1 _
  · intro i a
    rw [(projected_marginals q i a).1, hq.2]
  · intro i b
    rw [(projected_marginals q i b).2, hq.2]
  · intro z
    exact Finset.sum_nonneg fun _ _ => hq.1.1 _
  · intro z hz
    unfold sumPush at hz
    have hp : ∃ x ∈ Finset.univ.filter (fun x => blockSums val x = z), 0 < q x := by
      by_contra! hn
      have hzero : (∑ x ∈ Finset.univ.filter (fun x => blockSums val x = z), q x) = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hn x hx) (hq.1.1 x)
      exact hz.ne' hzero
    obtain ⟨x, hx, hpos⟩ := hp
    have he := (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, he⟩, he ▸ hfour x hpos⟩
  · unfold sumPush
    have hm (x : QState K) (_ : x ∈ Finset.univ) : blockSums val x ∈ sumStates val :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    rw [Finset.sum_fiberwise_of_maps_to hm]
    exact hq.1.2
  · intro i t
    rw [projected_total, sumPush_total]

theorem sum_law_lift {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (Y : (Fin 3 → ℝ) → ℝ) (_hp : ∀ i b, MassLaw (p i b)) :
    (∃ X, Reduced val p X Y) ↔
      ∃ q, Joint p q ∧ (∀ x, 0 < q x → fourPoint (blockSums val x)) ∧
        sumPush val q = Y ∧ ∀ s, splitMass val q s = splitFromSums val Y s := by
  constructor
  · rintro ⟨X, h⟩
    exact sum_law_realization val p X Y h
  · rintro ⟨q, hq, hfour, rfl, _⟩
    exact ⟨projected q, projected_reduced val p q hq hfour⟩

theorem coherent_sum_law_lift {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (Y : (Fin 3 → ℝ) → ℝ) (hp : ∀ i b, MassLaw (p i b))
    (hval : ∀ x, 0 ≤ val x) (htri : UniversalTriangles val p) :
    (∃ X, Reduced val p X Y) ↔
      ∃ q, Coherent val p q ∧ sumPush val q = Y ∧
        ∀ s, splitMass val q s = splitFromSums val Y s := by
  classical
  rw [sum_law_lift val p Y hp]
  constructor
  · rintro ⟨q, hq, hfour, hy, hs⟩
    refine ⟨q, ⟨hq, ?_⟩, hy, hs⟩
    intro x hx
    have hsupport (i : Fin 3) (b : Bool) : 0 < p i b (x i b) := by
      rw [← hq.2]
      apply hx.trans_le
      unfold quartetMarginal
      exact Finset.single_le_sum (f := q) (fun x _ => hq.1.1 x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    exact (four_point_quartet _ (fun _ _ => hval _)).mpr ⟨htri x hsupport, hfour x hx⟩
  · rintro ⟨q, ⟨hq, hadd⟩, hy, hs⟩
    refine ⟨q, hq, ?_, hy, hs⟩
    intro x hx
    exact ((four_point_quartet _ (fun _ _ => hval _)).mp (hadd x hx)).2

end PamPosteriorTrees
