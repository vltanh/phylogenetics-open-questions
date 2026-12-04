module
public import NeighbourWalk.Markov
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology

private def attenuation (c : Coord) (t : ℝ) := Real.exp (-c.rate*t)

private def base (c : Coord) (t : ℝ) := (1-attenuation c t)/(c.size:ℝ)

private theorem attenuation_add (c : Coord) (x y : ℝ) :
    attenuation c (x+y) = attenuation c x * attenuation c y := by
  unfold attenuation
  rw [mul_add, Real.exp_add]

private theorem complete_form (c : Coord) (t : ℝ) (i j : Fin c.size) :
    complete c t i j = base c t + if i = j then attenuation c t else 0 := by
  unfold complete base attenuation
  rw [sub_div, one_div, div_eq_mul_inv]
  split <;> ring

private theorem complete_symmetric (c : Coord) (t : ℝ) (i j : Fin c.size) :
    complete c t i j = complete c t j i := by
  simp only [complete_form, eq_comm]

private theorem complete_diagonal (c : Coord) (t : ℝ) (i : Fin c.size) :
    complete c t i i = c.factor t := by
  simp [complete_form, base, Coord.factor, attenuation]
  have hs : (c.size:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (i.isLt.trans_le' (Nat.zero_le _)))
  field_simp [hs]
  ring

private theorem size_pos_real (c : Coord) (hc : c.good) : (0:ℝ) < c.size := by
  exact_mod_cast (show 0 < c.size by have := hc.1; omega)

private theorem complete_stochastic (c : Coord) (hc : c.good) {t : ℝ} (ht : 0 ≤ t) :
    stochastic (complete c t) := by
  have hs := size_pos_real c hc
  intro i
  simp_rw [complete_form]
  constructor
  · intro j
    apply add_nonneg
    · unfold base attenuation
      apply div_nonneg _ hs.le
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.2.le) ht))
    · split
      · exact (Real.exp_pos _).le
      · exact le_rfl
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, base]
    field_simp [hs.ne']
    ring

private theorem complete_mul (c : Coord) (hc : c.good) (x y : ℝ) :
    complete c x * complete c y = complete c (x+y) := by
  let P : M c.size := fun _ _ => (c.size:ℝ)⁻¹
  have hs := size_pos_real c hc
  have pid : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : Fin c.size, (c.size:ℝ)⁻¹ * (c.size:ℝ)⁻¹) = (c.size:ℝ)⁻¹
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hs.ne']
  have form (t : ℝ) : complete c t =
      attenuation c t • (1 : M c.size) + (1-attenuation c t) • P := by
    ext i j
    rw [complete_form, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
    change _ = attenuation c t * (if i = j then 1 else 0) + _ * (c.size:ℝ)⁻¹
    unfold base
    rw [div_eq_mul_inv]
    split <;> ring
  rw [form, form, form, attenuation_add]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pid]
  module

private theorem complete_row_dot (c : Coord) (hc : c.good) (x y : ℝ) (r : Fin c.size) :
    (∑ i, complete c x r i * complete c y r i) = c.factor (x+y) := by
  simp_rw [complete_symmetric c y r]
  rw [← Matrix.mul_apply, complete_mul c hc, complete_diagonal]

private theorem coord_marginals (c : Coord) (hc : c.good) (T t : ℝ) (ht : 0 < t) (hT : t < T)
    (r : Fin c.size) :
    let w := coordTrip c T t r
    tripletMass w (fun _ _ _ => True) = 1 ∧
    tripletMass w (fun _ j k => j = k) = (c.mom T t).1 ∧
    tripletMass w (fun i _ k => i = k) = (c.mom T t).2.1 ∧
    tripletMass w (fun i j _ => i = j) = (c.mom T t).2.1 ∧
    tripletMass w (fun i j k => i = j ∧ j = k) = (c.mom T t).2.2 := by
  let U := complete c (T-t)
  let K := complete c t
  let L := complete c T
  let delta (a : Fin c.size) : ℝ := if a=r then 1 else 0
  have hd : rootLaw delta := by
    refine ⟨fun a => ?_, by simp [delta, Finset.sum_ite_eq']⟩
    unfold delta
    split <;> norm_num
  have hu : stochastic U := complete_stochastic c hc (sub_nonneg.mpr hT.le)
  have hk : stochastic K := complete_stochastic c hc ht.le
  have hl : stochastic L := complete_stochastic c hc (ht.trans hT).le
  have sem : U*K=L := by
    unfold U K L
    rw [complete_mul c hc, sub_add_cancel]
  have leaf : jointLeaf delta U K L = coordTrip c T t r := by
    funext i j k
    unfold jointLeaf coordTrip delta U K L
    simp [ite_mul]
  have drop (f : Fin c.size → ℝ) : (∑ a, delta a * f a) = f r := by
    simp [delta, ite_mul]
  have hSis : sister delta U K = (c.mom T t).1 := by
    unfold sister
    rw [drop]
    have pair (h : Fin c.size) : (∑ i, (K h i)^2) = c.factor (2*t) := by
      simp_rw [sq]
      unfold K
      rw [complete_row_dot c hc t t, two_mul]
    simp_rw [pair, ← Finset.sum_mul, (hu r).2, one_mul]
    rfl
  have hCross : cross delta L = (c.mom T t).2.1 := by
    unfold cross
    rw [drop]
    simp_rw [sq]
    unfold L
    rw [complete_row_dot c hc T T, ← two_mul]
    rfl
  let z := attenuation c t
  let beta := base c t
  let q := 2*beta*z+z^2
  have hSquare (h i : Fin c.size) : (K h i)^2 = beta^2 + if h=i then q else 0 := by
    unfold K
    rw [complete_form]
    by_cases he : h = i
    · simp only [he, ite_true, beta, q, z]
      ring
    · simp [he, beta]
  have hRow (i : Fin c.size) : (∑ h, U r h*(K h i)^2) = beta^2 + q*U r i := by
    simp_rw [hSquare, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hu r).2, one_mul]
    simp [mul_ite, mul_comm]
  have hJoint : joint delta U K L = (c.mom T t).2.2 := by
    unfold joint
    rw [drop]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have swap (i : Fin c.size) :
        (∑ h, U r h * (L r i * (K h i)^2)) = L r i * (beta^2 + q*U r i) := by
      rw [← hRow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    simp_rw [swap]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hl r).2, one_mul]
    have pull (i : Fin c.size) : L r i * (q*U r i) = q * (L r i * U r i) := by ring
    simp_rw [pull, ← Finset.mul_sum]
    unfold L U
    rw [complete_row_dot c hc T (T-t) r]
    let u : ℝ := (c.size:ℝ)⁻¹
    have diag (v : ℝ) : c.factor v = u+(1-u)*attenuation c v := by
      have hs := (size_pos_real c hc).ne'
      dsimp [Coord.factor, u, attenuation]
      field_simp [hs]
    have hAtt : attenuation c (T+(T-t)) * z = attenuation c (2*T) := by
      dsimp [z]
      rw [← attenuation_add, show T+(T-t)+t=2*T by ring]
    have hAtt2 : attenuation c (2*t) = z^2 := by
      rw [two_mul, attenuation_add, sq]
    change beta^2+q*c.factor (T+(T-t)) =
      u*c.factor (2*t)+(c.factor (2*T)-u)*(2*u+(1-2*u)*z)
    rw [diag, diag, diag, hAtt2, ← hAtt]
    have hBeta : beta = u*(1-z) := by
      unfold beta base u z
      rw [div_eq_mul_inv, mul_comm]
    rw [show q = 2*beta*z+z^2 from rfl, hBeta]
    ring
  obtain ⟨h0,h1,h2,h3,h4⟩ := markov_marginals delta U K hd hu hk
  dsimp only at h0 h1 h2 h3 h4 ⊢
  rw [sem, leaf, hSis, hCross, hJoint] at *
  exact ⟨h0,h1,h2,h3,h4⟩

private def tensorWeight (C : List Coord) (T t : ℝ) (pi : Tuple C → ℝ)
    (i j k : Tuple C) : ℝ :=
  ∑ r, pi r * ∏ e, coordTrip (C.get e) T t (r e) (i e) (j e) (k e)

private theorem tensor_mass_root (C : List Coord) (T t : ℝ) (pi : Tuple C → ℝ)
    (event : Tuple C → Tuple C → Tuple C → Prop) [∀ i j k, Decidable (event i j k)] :
    tripletMass (tensorWeight C T t pi) event =
      ∑ r, pi r * tripletMass (fun i j k => ∏ e,
        coordTrip (C.get e) T t (r e) (i e) (j e) (k e)) event := by
  unfold tripletMass tensorWeight
  have move (i j k : Tuple C) :
      (if event i j k then ∑ r, pi r * ∏ e, coordTrip (C.get e) T t (r e) (i e) (j e) (k e) else 0) =
      ∑ r, pi r * (if event i j k then
        ∏ e, coordTrip (C.get e) T t (r e) (i e) (j e) (k e) else 0) := by
    by_cases he : event i j k <;> simp [he]
  simp_rw [move, Finset.mul_sum]
  conv_lhs =>
    enter [2,i,2,j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem tensor_mass_product (C : List Coord) (T t : ℝ) (pi : Tuple C → ℝ)
    (event : Tuple C → Tuple C → Tuple C → Prop) [∀ i j k, Decidable (event i j k)]
    (localEvent : ∀ e : Fin C.length, Fin (C.get e).size → Fin (C.get e).size → Fin (C.get e).size → Prop)
    [∀ e i j k, Decidable (localEvent e i j k)]
    (hevent : ∀ i j k, event i j k ↔ ∀ e, localEvent e (i e) (j e) (k e)) :
    tripletMass (tensorWeight C T t pi) event =
      ∑ r, pi r * ∏ e, tripletMass (coordTrip (C.get e) T t (r e)) (localEvent e) := by
  rw [tensor_mass_root]
  refine Finset.sum_congr rfl fun r _ => congrArg (pi r * ·) ?_
  have mask (i j k : Tuple C) :
      (if event i j k then ∏ e, coordTrip (C.get e) T t (r e) (i e) (j e) (k e) else 0) =
        ∏ e, if localEvent e (i e) (j e) (k e) then
          coordTrip (C.get e) T t (r e) (i e) (j e) (k e) else 0 := by
    by_cases hm : event i j k
    · simp [hm, (hevent i j k).mp hm]
    · simp only [ite_eq_right hm]
      have hex : ∃ e, ¬localEvent e (i e) (j e) (k e) := by
        by_contra! hn
        exact hm ((hevent i j k).mpr hn)
      obtain ⟨e, he⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
  unfold tripletMass
  simp_rw [mask]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_sum]

theorem coordinate_product (C : List Coord) (hc : ∀ c∈C,c.good) (pi : Tuple C → ℝ)
    (hp : (∀ r,0≤pi r) ∧ ∑ r,pi r=1) (T t : ℝ) (ht : 0<t) (hT : t<T) :
    directProductCells C T t pi=productCells C T t := by
  have hd (v : Fin 5) :
      directProductCells C T t pi v =
        tripletMass (tensorWeight C T t pi) (fun i j k => outcome i j k = v) := by
    rw [tensor_mass_root]
    rfl
  funext v
  rw [hd]
  have localMom (e : Fin C.length) (r : Tuple C) :=
    coord_marginals (C.get e) (hc _ (List.get_mem C e)) T t ht hT (r e)
  have product (f : Coord → ℝ) : (∏ e, f (C.get e)) = (C.map f).prod := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem_eq_map C f)
  have equivalent (i j : Tuple C) : i = j ↔ ∀ e, i e = j e :=
    ⟨fun h e => congrFun h e, funext⟩
  have triple (i j k : Tuple C) : (i = j ∧ j = k) ↔ ∀ e, i e = j e ∧ j e = k e := by
    simp only [equivalent, forall_and]
  have allCells := cells_from_marginals (tensorWeight C T t pi) 1
    ((C.map fun c => (c.mom T t).1).prod) ((C.map fun c => (c.mom T t).2.1).prod)
    ((C.map fun c => (c.mom T t).2.2).prod) (by
      rw [tensor_mass_product C T t pi _ (fun _ _ _ _ => True) (by simp)]
      simp_rw [fun e r => (localMom e r).1, Finset.prod_const_one, mul_one, hp.2]) (by
      rw [tensor_mass_product C T t pi _ (fun _ _ j k => j = k)
        (fun _ j k => equivalent j k)]
      simp_rw [fun e r => (localMom e r).2.1, product (fun cr => (cr.mom T t).1), ← Finset.sum_mul, hp.2, one_mul]) (by
      rw [tensor_mass_product C T t pi _ (fun _ i _ k => i = k)
        (fun i _ k => equivalent i k)]
      simp_rw [fun e r => (localMom e r).2.2.1, product (fun cr => (cr.mom T t).2.1), ← Finset.sum_mul, hp.2, one_mul]) (by
      rw [tensor_mass_product C T t pi _ (fun _ i j _ => i = j)
        (fun i j _ => equivalent i j)]
      simp_rw [fun e r => (localMom e r).2.2.2.1, product (fun cr => (cr.mom T t).2.1), ← Finset.sum_mul, hp.2, one_mul]) (by
      rw [tensor_mass_product C T t pi _ (fun _ i j k => i = j ∧ j = k) triple]
      simp_rw [fun e r => (localMom e r).2.2.2.2, product (fun cr => (cr.mom T t).2.2), ← Finset.sum_mul, hp.2, one_mul])
  exact congrFun allCells v

end NeighbourWalk
