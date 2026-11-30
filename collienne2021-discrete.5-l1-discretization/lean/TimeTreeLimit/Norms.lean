import TimeTreeLimit.Defs

namespace TimeTreeLimit
noncomputable section

theorem l1_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l1 u v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem l1_self {N : ℕ} (u : Clock N) : l1 u u = 0 := by simp [l1]

theorem l1_symm {N : ℕ} (u v : Clock N) : l1 u v = l1 v u := by
  unfold l1
  apply Finset.sum_congr rfl
  intro i hi
  exact abs_sub_comm _ _

theorem l1_triangle {N : ℕ} (u v w : Clock N) :
    l1 u w ≤ l1 u v + l1 v w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_sub_le (u i) (v i) (w i))

theorem l1_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u v : Clock N) :
    l1 (fun i => a*u i) (fun i => a*v i) = a*l1 u v := by
  simp only [l1,← mul_sub,abs_mul,abs_of_nonneg ha,Finset.mul_sum]

theorem l1_translate {N : ℕ} (b : ℝ) (u v : Clock N) :
    l1 (fun i => u i+b) (fun i => v i+b) = l1 u v := by simp [l1]

theorem l2_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l2 u v := Real.sqrt_nonneg _

theorem l2_self {N : ℕ} (u : Clock N) : l2 u u = 0 := by simp [l2]

theorem l2_symm {N : ℕ} (u v : Clock N) : l2 u v = l2 v u := by
  unfold l2
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem l2_sq {N : ℕ} (u v : Clock N) :
    (l2 u v)^2 = ∑ i, (u i-v i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem l2_le_l1 {N : ℕ} (u v : Clock N) : l2 u v ≤ l1 u v := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : Fin N => |u i-v i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  have hs := l2_sq u v
  have hn := l1_nonneg u v
  have hp := l2_nonneg u v
  change (∑ i, (u i-v i)^2) ≤ (l1 u v)^2 at h
  nlinarith

theorem l1_le_sqrt_mul_l2 {N : ℕ} (u v : Clock N) :
    l1 u v ≤ Real.sqrt N * l2 u v := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin N => |u i-v i|) (fun _ : Fin N => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hn
  have hs := l2_sq u v
  have hprod : (Real.sqrt N * l2 u v)^2 = (N:ℝ)*∑ i, (u i-v i)^2 := by
    rw [mul_pow,hr,hs]
  have hp := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (l2_nonneg u v)
  have hl := l1_nonneg u v
  change (l1 u v)^2 ≤ (∑ i, (u i-v i)^2)*(N:ℝ) at hc
  nlinarith

theorem l2_triangle {N : ℕ} (u v w : Clock N) :
    l2 u w ≤ l2 u v + l2 v w := by
  let a : Clock N := fun i => u i-v i
  let b : Clock N := fun i => v i-w i
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hs1 := l2_sq u v
  have hs2 := l2_sq v w
  have hs3 := l2_sq u w
  have hp1 := l2_nonneg u v
  have hp2 := l2_nonneg v w
  have hp3 := l2_nonneg u w
  have inner : (∑ i, a i*b i) ≤ l2 u v*l2 v w := by
    have hprod : 0 ≤ l2 u v*l2 v w := mul_nonneg hp1 hp2
    have hsprod : (l2 u v*l2 v w)^2 =
        (∑ i, a i^2)*(∑ i, b i^2) := by
      rw [mul_pow,hs1,hs2]
    nlinarith
  have expand : (∑ i, (u i-w i)^2) =
      (∑ i, a i^2)+(∑ i, b i^2)+2*(∑ i, a i*b i) := by
    calc
      (∑ i, (u i-w i)^2) = ∑ i, (a i^2+b i^2+2*(a i*b i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [a,b]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  change (l2 u v)^2 = ∑ i, a i^2 at hs1
  change (l2 v w)^2 = ∑ i, b i^2 at hs2
  nlinarith

/-- Both norm comparisons persist along every genuine chamber walk. -/
theorem walk_cost_comparison {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (w : Walk Adj x y) :
    walkCost l2 w ≤ walkCost l1 w ∧
      walkCost l1 w ≤ Real.sqrt N * walkCost l2 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | segment c u v hu hv tail ih =>
      have h0 := l2_le_l1 u v
      have h1 := l1_le_sqrt_mul_l2 u v
      simp only [walkCost]
      constructor <;> nlinarith [ih.1,ih.2]
  | facet c d i u hu tie edge tail ih => exact ih

theorem walk_cost_nonneg {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y}
    (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
    (w : Walk Adj x y) : 0 ≤ walkCost norm w := by
  induction w with
  | nil => simp [walkCost]
  | segment c u v hu hv tail ih => exact add_nonneg (hn u v) ih
  | facet c d i u hu tie edge tail ih => exact ih

/-- The ordered-time projection is nonexpanding for either chamber norm. -/
theorem walk_projection_lower {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ)
    (self : ∀ u, norm u u = 0)
    (triangle : ∀ u v w, norm u w ≤ norm u v+norm v w)
    {x y} (w : Walk Adj x y) : norm x.2 y.2 ≤ walkCost norm w := by
  induction w with
  | nil c u hu => simpa [walkCost] using le_of_eq (self u)
  | @segment c u v hu hv z tail ih =>
      exact le_trans (triangle u v z.2) (add_le_add_left ih _)
  | facet c d i u hu tie edge tail ih => exact ih

theorem translated_l1 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l1 u (fun i => u i+a) = (N:ℝ)*a := by
  simp [l1,abs_of_nonneg ha]

theorem translated_l2 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l2 u (fun i => u i+a) = Real.sqrt N*a := by
  have hs := l2_sq u (fun i => u i+a)
  simp only [sub_add_cancel_left,neg_sq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hr := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hp := l2_nonneg u (fun i => u i+a)
  have hprod := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) ha
  nlinarith

/-- A chamber is isometric for either norm: the globally defined ordered-time
projection excludes shorter detours through other topologies. -/
theorem distance_in_one_chamber {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u v : Clock N}
    (hu : Cone u) (hv : Cone v)
    (norm : Clock N → Clock N → ℝ)
    (nonneg : ∀ x y, 0 ≤ norm x y) (self : ∀ x, norm x x = 0)
    (triangle : ∀ x y z, norm x z ≤ norm x y+norm y z) :
    distance Adj norm (c,u) (c,v) = norm u v := by
  let direct : Walk Adj (c,u) (c,v) := .segment c u v hu hv (.nil c v hv)
  have hcost : walkCost norm direct = norm u v := by simp [direct,walkCost]
  apply le_antisymm
  · rw [← hcost]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro r ⟨w,rfl⟩
      exact walk_cost_nonneg norm nonneg w
    · exact ⟨direct,rfl⟩
  · apply le_csInf
    · exact ⟨walkCost norm direct,⟨direct,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      exact walk_projection_lower norm self triangle w

theorem cone_translate {N : ℕ} {u : Clock N} (hu : Cone u)
    {a : ℝ} (ha : 0 ≤ a) : Cone (fun i => u i+a) := by
  exact ⟨fun i => add_nonneg (hu.1 i) ha,fun i j hij => add_le_add_right (hu.2 hij) a⟩

/-- The dimension factor sqrt(N) is attained within every ranked chamber. -/
theorem sharp_dimension_example {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u : Clock N} (hu : Cone u) :
    distance Adj l1 (c,u) (c,fun i => u i+1) = (N:ℝ) ∧
    distance Adj l2 (c,u) (c,fun i => u i+1) = Real.sqrt N := by
  have hv := cone_translate hu (show (0:ℝ) ≤ 1 by norm_num)
  constructor
  · rw [distance_in_one_chamber c hu hv l1 l1_nonneg l1_self l1_triangle,
      translated_l1 (by norm_num)]
    ring
  · rw [distance_in_one_chamber c hu hv l2 l2_nonneg l2_self l2_triangle,
      translated_l2 (by norm_num)]
    ring

theorem distance_norm_comparison {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × Clock N}
    (paths : Nonempty (Walk Adj x y)) :
    distance Adj l2 x y ≤ distance Adj l1 x y ∧
      distance Adj l1 x y ≤ Real.sqrt N * distance Adj l2 x y := by
  have nonempty (norm : Clock N → Clock N → ℝ) :
      {r | ∃ w : Walk Adj x y, walkCost norm w = r}.Nonempty := by
    rcases paths with ⟨w⟩
    exact ⟨walkCost norm w,⟨w,rfl⟩⟩
  have bdd (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v) :
      BddBelow {r | ∃ w : Walk Adj x y, walkCost norm w = r} := by
    refine ⟨0,?_⟩
    rintro r ⟨w,rfl⟩
    exact walk_cost_nonneg norm hn w
  have lewalk (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
      (w : Walk Adj x y) : distance Adj norm x y ≤ walkCost norm w :=
    csInf_le (bdd norm hn) ⟨w,rfl⟩
  constructor
  · apply le_csInf (nonempty l1)
    rintro r ⟨w,rfl⟩
    exact le_trans (lewalk l2 l2_nonneg w) (walk_cost_comparison w).1
  · have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hdiv : distance Adj l1 x y / Real.sqrt N ≤ distance Adj l2 x y := by
      apply le_csInf (nonempty l2)
      rintro r ⟨w,rfl⟩
      apply (div_le_iff₀ hs).mpr
      have h0 := lewalk l1 l1_nonneg w
      have h1 := (walk_cost_comparison w).2
      nlinarith
    have h := (div_le_iff₀ hs).mp hdiv
    nlinarith

theorem root_raise_cone {N : ℕ} {u : Clock (N+1)} (hu : Cone u) :
    Cone (Function.update u (Fin.last N) (u (Fin.last N)+1)) := by
  constructor
  · intro i
    by_cases hi : i = Fin.last N
    · simp only [Function.update_apply,hi,if_pos]
      linarith [hu.1 (Fin.last N)]
    · simpa [Function.update_apply,hi] using hu.1 i
  · intro i j hij
    by_cases hi : i = Fin.last N
    · have hj : j = Fin.last N := by
        apply Fin.ext
        have ht := j.isLt
        have hl : i.val ≤ j.val := hij
        simp only [hi,Fin.val_last] at hl
        omega
      simp [hi,hj]
    · by_cases hj : j = Fin.last N
      · have h := hu.2 (show i ≤ Fin.last N by exact Fin.le_last i)
        simp only [Function.update_apply,hi,if_false,hj,if_pos]
        linarith
      · simpa [Function.update_apply,hi,hj] using hu.2 hij

theorem root_raise_l1 {N : ℕ} (u : Clock (N+1)) :
    l1 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  calc
    _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
    _ = 1 := by simp

theorem root_raise_l2 {N : ℕ} (u : Clock (N+1)) :
    l2 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  have hs : (∑ i : Fin (N+1),
      (u i-Function.update u (Fin.last N) (u (Fin.last N)+1) i)^2) = 1 := by
    calc
      _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
      _ = 1 := by simp
  have h := l2_sq u (Function.update u (Fin.last N) (u (Fin.last N)+1))
  rw [hs] at h
  nlinarith [l2_nonneg u (Function.update u (Fin.last N) (u (Fin.last N)+1))]

theorem sharp_single_coordinate {N : ℕ} {C : Type*}
    {Adj : Slot (N+1) → C → C → Prop} (c : C) {u : Clock (N+1)} (hu : Cone u) :
    distance Adj l1 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 ∧
    distance Adj l2 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  constructor
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l1 l1_nonneg l1_self l1_triangle]
    exact root_raise_l1 u
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l2 l2_nonneg l2_self l2_triangle]
    exact root_raise_l2 u

/-- In every dimension at least two, the two intrinsic metrics admit no
single scalar conversion, already on one chamber. -/
theorem no_scalar_conversion (N : ℕ) {C : Type*}
    {Adj : Slot (N+2) → C → C → Prop} (c : C) :
    ¬ ∃ a : ℝ, ∀ u v : Clock (N+2), Cone u → Cone v →
      a*distance Adj l1 (c,u) (c,v) = distance Adj l2 (c,u) (c,v) := by
  rintro ⟨a,h⟩
  let u : Clock (N+2) := fun _ => 0
  have hu : Cone u := ⟨by intro i; simp [u],by intro i j hij; simp [u]⟩
  have hs := sharp_single_coordinate c hu
  have he := h u _ hu (root_raise_cone hu)
  rw [hs.1,hs.2] at he
  have ha : a = 1 := by linarith
  have ht := sharp_dimension_example c hu
  have he' := h u (fun i => u i+1) hu (cone_translate hu (by norm_num))
  rw [ht.1,ht.2,ha,one_mul] at he'
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ N+2 by positivity)
  have hn : (0:ℝ) ≤ N := by positivity
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at he'
  nlinarith

end

end TimeTreeLimit
