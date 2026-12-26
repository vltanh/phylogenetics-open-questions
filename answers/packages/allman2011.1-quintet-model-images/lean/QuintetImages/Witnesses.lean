import QuintetImages.Fibres

noncomputable section
namespace QuintetImages

theorem linear_constraints_insufficient :
    StrictLaw linearWitness ∧ BHull linearWitness ∧
      BalancedOrders linearWitness ∧ ¬ BModel ClosedUnit linearWitness := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [linearWitness,bEncode]
  · norm_num [linearWitness,bEncode,Fin.sum_univ_succ]
  · simp [BHull,linearWitness,b_decode_encode]
  · norm_num [BalancedOrders,linearWitness,bEncode]
  · intro h
    have hc := ((balanced_closed_image linearWitness).mp h).2
    norm_num [linearWitness,b_decode_encode,BClosed,ClosedUnit] at hc

theorem polynomial_equations_insufficient :
    StrictLaw algebraicWitness ∧ BHull algebraicWitness ∧
      BalancedOrders algebraicWitness ∧
      (bDecode algebraicWitness).m = (bDecode algebraicWitness).x*(bDecode algebraicWitness).r ∧
      ¬ BModel ClosedUnit algebraicWitness := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [algebraicWitness,bEncode]
  · norm_num [algebraicWitness,bEncode,Fin.sum_univ_succ]
  · simp [BHull,algebraicWitness,b_decode_encode]
  · norm_num [BalancedOrders,algebraicWitness,bEncode]
  · norm_num [algebraicWitness,b_decode_encode]
  · intro h
    have hc := ((balanced_closed_image algebraicWitness).mp h).2
    norm_num [algebraicWitness,b_decode_encode,BClosed,ClosedUnit] at hc

theorem algebraic_witness_extended_parameterization :
    algebraicWitness = balanced (1/2) (1/5) (5/2) := by
  apply congrArg bEncode
  apply BData.ext <;> norm_num [bParam]

theorem prime_nodes {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p) :
    Function.Injective (node p) ∧ ∀ a, 0 < node p a := by
  classical
  have nz (a : E → ℕ) (e : E) (_ : e ∈ Finset.univ) : p e ^ a e ≠ 0 :=
    pow_ne_zero _ (hp e).ne_zero
  have read (a : E → ℕ) (e : E) : (∏ j, p j ^ a j).factorization (p e) = a e := by
    rw [Nat.factorization_prod_apply (nz a), Finset.sum_eq_single e]
    · simp [Nat.factorization_pow, (hp e).factorization_self]
    · intro j _ h
      simp [Nat.factorization_pow, (hp j).factorization, hinj.ne h]
    · simp
  constructor
  · intro a b hab
    simp only [node, inv_inj, Nat.cast_inj] at hab
    funext e
    exact (read a e).symm.trans (hab ▸ read b e)
  · intro a
    apply inv_pos.mpr
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (nz a))

theorem sample_open {E : Type} (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e))
    (i : ℕ) (e : E) : OpenUnit (sample p i e) := by
  have h : (1 : ℝ) < p e := by exact_mod_cast (hp e).one_lt
  have h' := zero_lt_one.trans h
  exact ⟨pow_pos (inv_pos.mpr h') _, pow_lt_one₀ (inv_nonneg.mpr h'.le)
    (inv_lt_one_of_one_lt₀ h) (Nat.succ_ne_zero _)⟩

theorem sparse_zero {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (s : Finset (E → ℕ)) (b : (E → ℕ) → ℝ) :
    (∀ i : Fin s.card, ∑ a ∈ s, b a * powerTerm a (sample p i.val) = 0) ↔
      ∀ a ∈ s, b a = 0 := by
  classical
  have ev (a : E → ℕ) (i : ℕ) : powerTerm a (sample p i) = node p a ^ (i+1) := by
    simp only [powerTerm, sample, node, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_inv_distrib,
      ← Finset.prod_pow, inv_pow]
    apply Finset.prod_congr rfl
    intro e _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hn := prime_nodes p hp hinj
  let g := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z := fun j => node p (g j)
  let v := fun j => b (g j) * z j
  constructor
  · intro h
    have vz : v = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (show Function.Injective z from hn.1.comp (Subtype.val_injective.comp g.injective))
      intro i
      rw [← h i, ← Finset.sum_attach s]
      refine Fintype.sum_equiv g _ (fun a => b a.val * powerTerm a.val (sample p i.val)) ?_
      intro j
      dsimp [v, z]
      rw [ev, pow_succ]
      ring
    intro a ha
    obtain ⟨i, hi⟩ := g.surjective ⟨a, ha⟩
    have hv := congrFun vz i
    simp only [v, z, hi, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_right (hn.2 a).ne'
  · intro h i
    exact Finset.sum_eq_zero fun a ha => by rw [h a ha, zero_mul]

theorem group_powers {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ) :
    ∃ coef : (E → ℕ) → ℝ, ∀ x, pullback a b c x =
      ∑ u ∈ powerSums d a, coef u * powerTerm u x := by
  classical
  let w := fun f : Fin d → H => ∑ i, a (f i)
  let k := fun f : Fin d → H => ∑ j, c j * ∏ i, b j i (f i)
  refine ⟨fun u => ∑ f with w f = u, k f, fun x => ?_⟩
  have hm : ∀ f ∈ Finset.univ, w f ∈ powerSums d a :=
    fun f hf => Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hpow (f : Fin d → H) : (∏ i, powerTerm (a (f i)) x) = powerTerm (w f) x := by
    simp only [powerTerm, w, Finset.sum_apply]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun e _ => (Finset.prod_pow_eq_pow_sum _ _ _)
  calc
    pullback a b c x = ∑ f, k f * powerTerm (w f) x := by
      unfold pullback
      simp only [Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      simp only [k, Finset.sum_mul, Finset.prod_mul_distrib, hpow, mul_assoc]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]

theorem invariant_test {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ)
    (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (D : ℝ → Prop) (hD : ∀ t, OpenUnit t → D t) :
    (∀ x, (∀ e, D (x e)) → pullback a b c x = 0) ↔
      ∀ i : Fin (powerSums d a).card, pullback a b c (sample p i.val) = 0 := by
  constructor
  · exact fun h i => h _ fun e => hD _ (sample_open p hp _ e)
  · intro h x _
    obtain ⟨k, hk⟩ := group_powers a b c
    simp_rw [hk] at h
    have hc := (sparse_zero p hp hinj _ k).mp h
    rw [hk]
    exact Finset.sum_eq_zero fun u hu => by rw [hc u hu, zero_mul]

theorem sample_lower_bound {E : Type} [Fintype E] (s : Finset (E → ℕ)) {r : ℕ}
    (hr : r < s.card) (x : Fin r → E → ℝ) :
    ∃ b : s → ℝ, b ≠ 0 ∧ ∀ i, ∑ u : s, b u * powerTerm u.val (x i) = 0 := by
  classical
  let A : Matrix (Fin r) s ℝ := fun i u => powerTerm u.val (x i)
  have h : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hr)
  obtain ⟨b, hb, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨b, hn, fun i => ?_⟩
  have h0 := congrFun (LinearMap.mem_ker.mp hb) i
  change A.mulVec b i = 0 at h0
  simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h0

theorem six_contrast (x y z t : ℝ) :
    contrast (caterpillar x y (z^6)) (caterpillar y z (t^6))
      (caterpillar (x*y) z (t^6)) = 0 := by
  simp [contrast, caterpillar, c_decode_encode, cParam]

theorem six_average (x y z t a b c d : ℝ) :
    contrast (average (caterpillar x y (z^6)) (caterpillar a b (c^6)))
      (average (caterpillar y z (t^6)) (caterpillar b c (d^6)))
      (average (caterpillar (x*y) z (t^6)) (caterpillar (a*b) c (d^6))) =
      (x-a)*(y-b)/4 := by
  have h (u v : Law) : (cDecode (average u v)).x = ((cDecode u).x + (cDecode v).x)/2 := by
    simp only [cDecode, average]
    ring
  simp only [contrast, h, caterpillar, c_decode_encode, cParam]
  ring

theorem balanced_nontrivial (x y z : ℝ) (hy : ClosedUnit y) (hz : ClosedUnit z) :
    (∃ u v, ClosedUnit u ∧ ClosedUnit v ∧ (u, v) ≠ (y, z) ∧
      balanced x y z = balanced x u v) ↔ x*(y*z) = 0 ∧ y*z < 1 := by
  have h : ClosedUnit (y*z) :=
    ⟨mul_nonneg hy.1 hz.1, (mul_le_of_le_one_right hy.1 hz.2).trans hy.2⟩
  have one (a b : ℝ) (ha : ClosedUnit a) (hb : ClosedUnit b) (hab : a*b = 1) :
      (a, b) = ((1 : ℝ), 1) := by
    have h1 := mul_le_of_le_one_right ha.1 hb.2
    have h2 := mul_le_of_le_one_left hb.1 ha.2
    exact Prod.ext (le_antisymm ha.2 (hab ▸ h1)) (le_antisymm hb.2 (hab ▸ h2))
  constructor
  · rintro ⟨u, v, hu, hv, ne, eq⟩
    obtain ⟨_, he, he'⟩ := (balanced_fibre x y z x u v hy.1 hu.1).mp eq
    refine ⟨he'.resolve_right (fun hh => ne (Prod.ext hh.1.symm hh.2.symm)),
      lt_of_le_of_ne h.2 ?_⟩
    intro heq
    exact ne ((one u v hu hv (he.symm.trans heq)).trans (one y z hy hz heq).symm)
  · rintro ⟨h0, hlt⟩
    have ho : ClosedUnit 1 := ⟨zero_le_one, le_rfl⟩
    by_cases he : ((1 : ℝ), y*z) = (y,z)
    · refine ⟨y*z, 1, h, ho, ?_, (balanced_fibre _ _ _ _ _ _ hy.1 h.1).mpr
        ⟨rfl, (mul_one _).symm, Or.inl h0⟩⟩
      intro he'
      exact hlt.ne (congrArg Prod.fst (he'.trans he.symm))
    · exact ⟨1, y*z, ho, h, he, (balanced_fibre _ _ _ _ _ _ hy.1 ho.1).mpr
        ⟨rfl, (one_mul _).symm, Or.inl h0⟩⟩

end QuintetImages
