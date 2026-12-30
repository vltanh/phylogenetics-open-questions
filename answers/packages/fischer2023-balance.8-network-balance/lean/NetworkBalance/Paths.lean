module
public import NetworkBalance.Verified
import all NetworkBalance.Defs
import all NetworkBalance.Verified

@[expose] public noncomputable section
namespace NetworkBalance
variable {k : ℕ}
local notation "V" => Fin (k+1)

theorem sum_toList {α : Type} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  classical
  rw [← List.sum_toFinset f s.nodup_toList, Finset.toList_toFinset]

private theorem sum_flat {α β : Type} (s : Finset α) (g : α → List β) (f : β → ℝ) :
    ((s.toList.flatMap g).map f).sum = ∑ i ∈ s, ((g i).map f).sum := by
  rw [← sum_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih => simp [ih]

theorem route_order (g : Net k) {d : ℕ} {x : V} {p : List V}
    (hp : p ∈ routes g d x) : x ∈ p ∧ ∀ y ∈ p, x ≤ y := by
  induction d generalizing p x with
  | zero =>
    rw [routes.eq_1] at hp
    split at hp
    · simp at hp; subst p; simp
    · simp at hp
  | succ d ih =>
    rw [routes.eq_2] at hp
    split at hp
    · simp at hp; subst p; simp
    · obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      refine ⟨by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact le_rfl
      exact (g.increasing _ _ (Finset.mem_toList.mp hv)).le.trans ((ih hl).2 _ hy)

theorem probability_cons (g : Net k) (x : V) {p : List V} (hp : p ≠ []) :
    probability g (x :: p) = (1 / (g.child x).card) * probability g p := by
  simp [probability, List.dropLast_cons_of_ne_nil hp]

def weight (F : V → ℝ) (p : List V) := ∑ v : V, if v ∈ p then F v else 0

private theorem weight_add (F : V → ℝ) (x : V) (p : List V) (hx : x ∉ p) :
    weight F (x :: p) = F x + weight F p := by
  have eq (v : V) : (if v ∈ x :: p then F v else 0) =
      (if v = x then F v else 0) + (if v ∈ p then F v else 0) := by
    by_cases h : v = x
    · simp [h, hx]
    · simp [h]
  simp only [weight, eq, Finset.sum_add_distrib]
  simp

def toll (g : Net k) (F : V → ℝ) (x : V) :=
  F x - (1 / ((g.child x).card : ℝ)) * ∑ y ∈ g.child x, F y

private theorem expectation_step (g : Net k) {d : ℕ} {x : V}
    (h : (g.child x).card ≠ 0) (F : List V → ℝ) (a : ℝ)
    (he : ∀ y ∈ g.child x, ∀ p ∈ routes g d y, F (x :: p) = a + F p)
    (hm : ∀ y ∈ g.child x, ((routes g d y).map (probability g)).sum = 1) :
    ((routes g (d+1) x).map (fun p => probability g p * F p)).sum =
      a + (1 / ((g.child x).card : ℝ)) * ∑ y ∈ g.child x,
        ((routes g d y).map (fun p => probability g p * F p)).sum := by
  let c := (1 / ((g.child x).card : ℝ))
  have aux : ∑ _ ∈ g.child x, c * a = a := by
    have hc : ((g.child x).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold c; field_simp
  rw [routes.eq_2, ite_eq_right h, sum_flat, Finset.mul_sum]
  conv_rhs => lhs; rw [← aux]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [List.map_map]
  have eq : ((routes g d y).map ((fun p => probability g p * F p) ∘ (x :: ·))) =
      ((routes g d y).map fun p => c * a * probability g p + c * (probability g p * F p)) := by
    apply List.map_congr_left
    intro p hp
    have hp' : p ≠ [] := List.ne_nil_of_mem (route_order g hp).1
    simp only [Function.comp_apply, probability_cons g x hp', he y hy p hp]
    unfold c
    ring
  rw [eq, List.sum_map_add, List.sum_map_mul_left, hm y hy, mul_one, List.sum_map_mul_left]

theorem routes_mass (g : Net k) {d : ℕ} {x : V} (hd : k ≤ x.val + d) :
    ((routes g d x).map (probability g)).sum = 1 := by
  induction d generalizing x with
  | zero =>
    have h : (g.child x).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy; have := g.increasing x y hy; omega
    simp [routes.eq_1, h, probability]
  | succ d ih =>
    by_cases h : (g.child x).card = 0
    · simp [routes.eq_2, h, probability]
    have hm : ∀ y ∈ g.child x, ((routes g d y).map (probability g)).sum = 1 := by
      intro y hy; have := g.increasing x y hy; exact ih (by omega)
    have hc : ((g.child x).card : ℝ) ≠ 0 := by exact_mod_cast h
    have aux := expectation_step g h (fun _ => 1) 0 (by simp) hm
    simpa [hm, Finset.sum_congr rfl hm, hc] using aux

private theorem child_fresh (g : Net k) {d : ℕ} {x y : V} {p : List V}
    (hy : y ∈ g.child x) (hp : p ∈ routes g d y) : x ∉ p := by
  intro h
  exact (g.increasing x y hy).not_ge ((route_order g hp).2 _ h)

theorem price (g : Net k) (F : V → ℝ) {d : ℕ} {x : V} (hd : k ≤ x.val + d) :
    ((routes g d x).map fun p => probability g p * weight (toll g F) p).sum = F x := by
  induction d generalizing x with
  | zero =>
    have h : (g.child x).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy; have := g.increasing x y hy; omega
    simp [routes.eq_1, h, probability, weight, toll]
  | succ d ih =>
    by_cases h : (g.child x).card = 0
    · simp [routes.eq_2, h, probability, weight, toll]
    have hd' (y : V) (hy : y ∈ g.child x) : k ≤ y.val + d := by
      have := g.increasing x y hy
      omega
    rw [expectation_step g h _ (toll g F x)
      (fun _ hy p hp => weight_add _ _ _ (child_fresh g hy hp))
      (fun y hy => routes_mass g (hd' y hy))]
    rw [Finset.sum_congr rfl (fun y hy => ih (hd' y hy))]
    exact sub_add_cancel ..

theorem path_log (g : Net k) {d : ℕ} {x : V} {p : List V} (hp : p ∈ routes g d x) :
    0 < probability g p ∧ -bit (probability g p) =
      weight (fun v => bit (g.child v).card) p := by
  induction d generalizing x p with
  | zero =>
    rw [routes.eq_1] at hp
    split at hp
    next h => simp at hp; subst p; simp [weight, probability, bit, h]
    next => simp at hp
  | succ d ih =>
    rw [routes.eq_2] at hp
    split at hp
    next h => simp at hp; subst p; simp [weight, probability, bit, h]
    next h =>
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      obtain ⟨hpos,he⟩ := ih hq
      have hc := Finset.card_pos.mpr ⟨y, Finset.mem_toList.mp hy⟩
      have hcp : (0:ℝ) < (g.child x).card := by exact_mod_cast hc
      rw [probability_cons g x (List.ne_nil_of_mem (route_order g hq).1),
          weight_add _ _ _ (child_fresh g (Finset.mem_toList.mp hy) hq), ← he]
      refine ⟨by positivity, ?_⟩
      unfold bit
      rw [Real.log_mul (by positivity) hpos.ne', one_div, Real.log_inv]
      ring

theorem price_sum (g : Net k) (F : V → ℝ) :
    ((routesFrom g).map fun p => probability g p * weight F p).sum =
      ∑ v, visits g v * F v := by
  unfold visits
  induction routesFrom g with
  | nil => simp
  | cons p l ih =>
    have aux (v : V) : (((p :: l).filter (fun q => decide (v ∈ q))).map (probability g)).sum =
        (if v ∈ p then probability g p else 0) +
        ((l.filter (fun q => decide (v ∈ q))).map (probability g)).sum := by
      by_cases h : v ∈ p <;> simp [h]
    simp only [List.map_cons, List.sum_cons, aux, add_mul, Finset.sum_add_distrib, ih]
    simp [weight, Finset.mul_sum, mul_ite, ite_mul]

theorem cost_balance (g : Net k) (F : V → ℝ) :
    ∑ v, visits g v * F v = F 0 + ∑ v, flow g v * ∑ y ∈ g.child v, F y := by
  have h := price g F (x := 0) (d := k + 1) (by omega)
  rw [← routesFrom, price_sum] at h
  simp only [toll, mul_sub, ← mul_assoc, mul_one_div, Finset.sum_sub_distrib] at h
  unfold flow
  exact (sub_eq_iff_eq_add.mp h)

theorem occupancy (g : Net k) (x : V) :
    visits g x = (if x = 0 then 1 else 0) + ∑ y ∈ parents g x, flow g y := by
  have h := cost_balance g (fun v => if v = x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  simpa [parents, Finset.sum_filter, eq_comm] using h

theorem forward_entropy (g : Net k) :
    H ((routesFrom g).map (probability g)) = forwardSum g := by
  unfold H forwardSum
  rw [List.map_map, ← price_sum]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, ← (path_log g hp).2]
  ring

@[simp] theorem parents_root (g : Net k) : parents g 0 = ∅ := by
  simp [parents, Finset.filter_eq_empty_iff]
  intro u hu
  exact (Fin.zero_le u).not_gt (g.increasing u 0 hu)

@[simp] theorem visits_root (g : Net k) : visits g 0 = 1 := by
  simpa using occupancy g 0

theorem visits_nonneg (g : Net k) (v : V) : 0 ≤ visits g v := by
  unfold visits
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact (path_log g (List.mem_filter.mp hp).1).1.le

theorem visits_pos (g : Net k) (v : V) : 0 < visits g v := by
  induction g.rooted v with
  | refl => simp
  | @tail u w _ hw ih =>
    have hc : 0 < (g.child u).card := Finset.card_pos.mpr ⟨w, hw⟩
    rw [occupancy]
    refine add_pos_of_nonneg_of_pos (by split <;> norm_num) ?_
    refine Finset.sum_pos' (fun i _ => div_nonneg (visits_nonneg g i) (by positivity)) ?_
    exact ⟨u, by simp [parents, hw], div_pos ih (by positivity)⟩

theorem flow_pos (g : Net k) {u v : V} (h : u ∈ parents g v) : 0 < flow g u := by
  have hc := Finset.card_pos.mpr ⟨v, (Finset.mem_filter.mp h).2⟩
  exact div_pos (visits_pos g u) (by positivity)

theorem incoming (g : Net k) {v : V} (hv : v ≠ 0) :
    ∑ u ∈ parents g v, flow g u = visits g v := by
  simpa [hv] using (occupancy g v).symm


end NetworkBalance
