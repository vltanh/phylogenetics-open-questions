import TimeTreeLimit.Defs

namespace TimeTreeLimit
noncomputable section

/-- The elementary algebra behind the rank-slack change of variables. -/
theorem max_translate (a b c : ℝ) : max (a+c) (b+c) = max a b + c := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left hba, max_eq_left (by linarith)]

theorem stair_embed {N : ℕ} (δ : ℝ) (u : IClock N) :
    stair δ (slack δ u) = embed δ u := by
  funext i
  simp only [stair,slack,embed]
  ring

/-- Every actual raise/cross/settle clock operation is conjugated to its
zero-unit version by subtracting the occupied-rank staircase. -/
theorem step_clock_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (stair δ u) (stair δ v) =
      stair δ (stepClock 0 e u v) := by
  cases e with
  | raise i =>
      funext j
      by_cases hij : i ≤ j
      · simp only [stepClock,stair,if_pos hij,mul_zero,add_zero]
        have h : v i + (i.val:ℝ)*δ + ((j.val:ℝ)-i.val)*δ =
            v i + (j.val:ℝ)*δ := by ring
        rw [h,max_translate]
      · simp [stepClock,stair,hij]
  | cross i =>
      funext j
      by_cases e : j = i.hi
      · subst j
        simp only [stepClock,stair,Function.update_self,add_zero]
        simp only [Slot.lo,Slot.hi]
        push_cast
        ring
      · simp [stepClock,stair,Function.update,e]
  | settle i =>
      funext j
      by_cases e : j = i
      · subst j; simp [stepClock,stair]
      · simp [stepClock,stair,Function.update,e]

/-- Length changes keep their cost; a crossing adds exactly the mesh width. -/
theorem step_cost_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (stair δ u) (stair δ v) =
      stepCost 0 e u v + δ*eventCross e := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_stair,eventCross,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [stair]
      ring
  | cross i =>
      simp only [stepCost,stair,eventCross,mul_one,Slot.lo,Slot.hi]
      push_cast
      ring
  | settle i => simp [stepCost,stair,eventCross]

/-- Exact full-program identity, including its final clock state. This is an
algebraic theorem for every finite schedule, with no validity assumptions. -/
theorem execute_stair {N : ℕ} (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (stair δ u) (stair δ v) =
      (stair δ (execute 0 es u v).1,
        (execute 0 es u v).2 + δ*(crossings es : ℝ)) := by
  induction es generalizing u with
  | nil => simp [execute,crossings]
  | cons e es ih =>
      simp only [execute,step_clock_stair]
      rw [ih,step_cost_stair]
      apply Prod.ext
      · rfl
      · cases e <;> simp only [crossings,eventCross,Nat.cast_add,Nat.cast_one] <;> ring

/-- The graph's extra rank charge is exactly the number of ranked crossings. -/
theorem grid_program_decomposition {N : ℕ} (δ : ℝ) (es : List (Event N))
    (u v : IClock N) :
    (execute δ es (embed δ u) (embed δ v)).2 =
      value es (slack δ u) (slack δ v) + δ*(crossings es : ℝ) := by
  rw [← stair_embed δ u,← stair_embed δ v,execute_stair]
  rfl

theorem continuous_step_clock {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepClock δ e p.1 p.2) := by
  apply continuous_pi
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        fun_prop
      · simp only [stepClock,if_neg h]
        fun_prop
  | cross i =>
      by_cases h : j = i.hi
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop
  | settle i =>
      by_cases h : j = i
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop

theorem continuous_step_cost {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepCost δ e p.1 p.2) := by
  have hs := continuous_step_clock δ e
  cases e with
  | raise i =>
      simp only [stepCost]
      apply continuous_finsetSum
      intro j hj
      exact ((continuous_apply j).comp hs).sub (by fun_prop)
  | cross i => simp only [stepCost]; fun_prop
  | settle i => simp only [stepCost]; fun_prop

/-- The zero-unit value is continuous even at simultaneous-time faces. -/
theorem continuous_execute {N : ℕ} (δ : ℝ) (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => execute δ es p.1 p.2) := by
  induction es with
  | nil => simp only [execute]; fun_prop
  | cons e es ih =>
      have ht : Continuous (fun p : Clock N × Clock N =>
          execute δ es (stepClock δ e p.1 p.2) p.2) :=
        ih.comp ((continuous_step_clock δ e).prodMk continuous_snd)
      exact ht.fst.prodMk ((continuous_step_cost δ e).add ht.snd)

theorem continuous_value {N : ℕ} (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => value es p.1 p.2) :=
  (continuous_execute 0 es).snd

theorem max_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (a*x) (a*y) = a*max x y := by
  by_cases h : x ≤ y
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · have h' : y ≤ x := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' ha)]

theorem step_clock_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      fun j => a*stepClock δ e u v j := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show a*v i + ((j.val:ℝ)-i.val)*(a*δ) =
          a*(v i + ((j.val:ℝ)-i.val)*δ) by ring,max_scale ha]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock,mul_add]
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      a*stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_scale ha,mul_sub,Finset.mul_sum]
  | cross i => simp [stepCost,mul_sub]
  | settle i => simp [stepCost,mul_sub]

theorem execute_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute (a*δ) es (fun j => a*u j) (fun j => a*v j) =
      ((fun j => a*(execute δ es u v).1 j), a*(execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_scale ha]
      rw [ih,step_cost_scale ha]
      simp only [mul_add]

theorem value_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : List (Event N)) (u v : Clock N) :
    value es (fun j => a*u j) (fun j => a*v j) = a*value es u v := by
  have h := congrArg Prod.snd (execute_scale ha 0 es u v)
  simpa only [value,mul_zero] using h

/-- Adding the same age to all internal nodes changes neither event costs
nor their total, including at degenerate faces. -/
theorem step_clock_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (fun j => u j+b) (fun j => v j+b) =
      fun j => stepClock δ e u v j+b := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show v i+b+((j.val:ℝ)-i.val)*δ = v i+((j.val:ℝ)-i.val)*δ+b by ring,
          max_translate]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock]; ring
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (fun j => u j+b) (fun j => v j+b) = stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_translate]
      apply Finset.sum_congr rfl
      intro j hj
      ring
  | cross i => simp [stepCost]
  | settle i => simp [stepCost]

theorem execute_translate {N : ℕ} (b δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (fun j => u j+b) (fun j => v j+b) =
      ((fun j => (execute δ es u v).1 j+b), (execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_translate]
      rw [ih,step_cost_translate]

theorem value_translate {N : ℕ} (b : ℝ) (es : List (Event N)) (u v : Clock N) :
    value es (fun j => u j+b) (fun j => v j+b) = value es u v := by
  simpa only [value] using congrArg (fun x : Clock N × ℝ => x.2)
    (execute_translate b 0 es u v)

theorem max_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b-max c d| ≤ ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  have h0 : max a b ≤ max c d+ε := by
    apply max_le
    · have := le_max_left c d; linarith
    · have := le_max_right c d; linarith
  have h1 : max c d ≤ max a b+ε := by
    apply max_le
    · have := le_max_left a b; linarith
    · have := le_max_right a b; linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem difference_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a-b)-(c-d)| ≤ 2*ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem step_clock_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    ∀ i, |stepClock 0 e u v i-stepClock 0 e u' v' i| ≤ ε := by
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simpa [stepClock,h] using max_close (hu j) (hv i)
      · simpa [stepClock,h] using hu j
  | cross i =>
      by_cases h : j = i.hi
      · subst j; simpa [stepClock] using hu i.lo
      · simpa [stepClock,Function.update,h] using hu j
  | settle i =>
      by_cases h : j = i
      · subst j; simpa [stepClock] using hv i
      · simpa [stepClock,Function.update,h] using hu j

theorem step_cost_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    |stepCost 0 e u v-stepCost 0 e u' v'| ≤ 2*((N:ℝ)+1)*ε := by
  have hs := step_clock_close e hu hv
  cases e with
  | raise i =>
      simp only [stepCost,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j : Fin N, |(stepClock 0 (.raise i) u v j-u j)-
            (stepClock 0 (.raise i) u' v' j-u' j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, 2*ε := Finset.sum_le_sum (fun j _ => difference_close (hs j) (hu j))
        _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; nlinarith
  | cross i =>
      have h := difference_close (hu i.hi) (hu i.lo)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i.hi-u i.lo)-(u' i.hi-u' i.lo)| ≤ _
      nlinarith [mul_nonneg hN hε]
  | settle i =>
      have h := difference_close (hu i) (hv i)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i-v i)-(u' i-v' i)| ≤ _
      nlinarith [mul_nonneg hN hε]

/-- An explicit perturbation bound, valid through every branch and every tie.
It supplies the analytic limit used in the metric-transfer theorem. -/
theorem execute_close {N : ℕ} (es : List (Event N))
    {u v u' v' : Clock N} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    (∀ i, |(execute 0 es u v).1 i-(execute 0 es u' v').1 i| ≤ ε) ∧
    |(execute 0 es u v).2-(execute 0 es u' v').2| ≤
      2*((N:ℝ)+1)*(es.length:ℝ)*ε := by
  induction es generalizing u u' with
  | nil => simpa [execute] using And.intro hu (show |(0:ℝ)-0| ≤ 0 by norm_num)
  | cons e es ih =>
      have hclock := step_clock_close e hu hv
      have htail := ih hclock
      have hcost := step_cost_close e hε hu hv
      constructor
      · exact htail.1
      · have hadd := abs_add_le
          (stepCost 0 e u v-stepCost 0 e u' v')
          ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2)
        simp only [execute,List.length_cons,Nat.cast_add,Nat.cast_one]
        have heq : stepCost 0 e u v+(execute 0 es (stepClock 0 e u v) v).2-
            (stepCost 0 e u' v'+(execute 0 es (stepClock 0 e u' v') v').2) =
            (stepCost 0 e u v-stepCost 0 e u' v')+
            ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2) := by ring
        rw [heq]
        nlinarith [htail.2]

end

end TimeTreeLimit
