module

public import SharpSmall.Defs

@[expose] public section

namespace SharpSmall
open Finset
open scoped Classical BigOperators

theorem two_smallest_exchange (u v s x : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hs : 0 ≤ s ∧ s ≤ 2/3) (hx : 0 ≤ x ∧ x ≤ s) :
    excess u x + excess v (s-x) ≤ max (excess u s) (excess v s) := by
  by_cases sz : s = 0
  · have xz : x = 0 := by linarith
    simp [sz,xz,excess]
  have sp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm sz)
  have middle_nonneg : 0 ≤ 6 - (2+u)*(s+x) - (2+v)*(2*s-x) := by
    have hu' := mul_le_mul_of_nonneg_right (show 2+u ≤ 3 by linarith [hu.2])
      (show 0 ≤ s+x by linarith [hx.1,hs.1])
    have hv' := mul_le_mul_of_nonneg_right (show 2+v ≤ 3 by linarith [hv.2])
      (show 0 ≤ 2*s-x by linarith [hx.2,hs.1])
    linarith [hs.2]
  have gap : 0 ≤ x * (s-x) * s * (6-(2+u)*(s+x)-(2+v)*(2*s-x)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hs.1) middle_nonneg
  have chord : s * (excess u x + excess v (s-x)) ≤ x * excess u s + (s-x) * excess v s := by
    have algebra : x * excess u s + (s-x) * excess v s -
        s * (excess u x + excess v (s-x)) =
        x * (s-x) * s * (6-(2+u)*(s+x)-(2+v)*(2*s-x)) := by
      unfold excess
      ring
    rw [← algebra] at gap
    exact sub_nonneg.mp gap
  apply le_of_mul_le_mul_left _ sp
  calc
    _ ≤ x * excess u s + (s-x) * excess v s := chord
    _ ≤ x * max (excess u s) (excess v s) + (s-x) * max (excess u s) (excess v s) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx.1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hx.2))
    _ = _ := by ring

private theorem unary_score_bound {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    excess u x ≤ 4/(2+u)^2 := by
  have hp : 0 < 2+u := by linarith
  have identity : 4/(2+u)^2 - excess u x = ((2+u)*x-2)^2 * ((2+u)*x+1)/(2+u)^2 := by
    unfold excess
    field_simp
    ring
  rw [← sub_nonneg,identity]
  positivity

private theorem unary_score_at {u : ℝ} (hu : 0 ≤ u) :
    excess u (2/(2+u)) = 4/(2+u)^2 := by
  have hp : 0 < 2+u := by linarith
  unfold excess
  field_simp
  ring

private theorem unary_capacity_at {a : ℝ} (ha : 0 < a) :
    (Real.sqrt (1-4/(2+a⁻¹^2)^2))⁻¹ = unary a := by
  have hd : 0 < 2+a⁻¹^2 := by positivity
  have he : 1-4/(2+a⁻¹^2)^2 = (4*a^2+1)/(2*a^2+1)^2 := by
    field_simp
    ring
  rw [he,Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs,
    abs_of_pos (by positivity : 0 < 2*a^2+1), inv_div]
  rfl

private theorem binary_gap {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x^3/a^2+(1-x)^3/b^2-(a+b)⁻¹^2 =
      ((a+b)*x-a)^2 * (2*a*b+a^2*(1-x)+b^2*x) / (a^2*b^2*(a+b)^2) := by
  have hab : 0 < a+b := add_pos ha hb
  field_simp
  ring

theorem unary_binary (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z =
      (Real.sqrt (1-excess (a⁻¹^2) x))⁻¹} (unary a) ∧
    IsLeast {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z=x^3/a^2+(1-x)^3/b^2} ((a+b)⁻¹^2) := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  constructor
  · let u := a⁻¹^2
    have hu : 0 < u := by positivity
    have score_lt : 4/(2+u)^2 < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have equality : (Real.sqrt (1-4/(2+u)^2))⁻¹ = unary a := unary_capacity_at ap
    constructor
    · refine ⟨2/(2+u), by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [unary_score_at hu.le,equality]
    · rintro z ⟨x,x0,_,rfl⟩
      have lo : 1-4/(2+u)^2 ≤ 1-excess u x := sub_le_sub_left (unary_score_bound hu.le x0) _
      rw [← equality]
      exact (inv_le_inv₀ (Real.sqrt_pos.2 (lt_of_lt_of_le (sub_pos.mpr score_lt) lo))
        (Real.sqrt_pos.2 (sub_pos.mpr score_lt))).2 (Real.sqrt_le_sqrt lo)
  · constructor
    · have pp : 0 < a+b := add_pos ap bp
      refine ⟨a/(a+b), by positivity, (div_le_iff₀ pp).2 (by linarith), ?_⟩
      have he : (a+b)*(a/(a+b))-a = 0 := by field_simp; ring
      have hg := binary_gap (x := a/(a+b)) ap bp
      rw [he,zero_pow (by decide),zero_mul,zero_div,sub_eq_zero] at hg
      exact hg.symm
    · rintro z ⟨x,x0,x1,rfl⟩
      rw [← sub_nonneg,binary_gap ap bp]
      have hx : 0 ≤ 1-x := sub_nonneg.mpr x1
      positivity

private theorem unary_derivative (a : ℝ) :
    HasDerivAt unary (8*a^3/(Real.sqrt (4*a^2+1))^3) a := by
  let r := Real.sqrt (4*a^2+1)
  have rp : 0 < r := by dsimp [r]; positivity
  have rs : r^2 = 4*a^2+1 := Real.sq_sqrt (by positivity)
  have sq := hasDerivAt_pow 2 a
  have hn : HasDerivAt (fun c : ℝ => 2*c^2+1) (4*a) a := by
    convert (sq.const_mul 2).add_const 1 using 1; ring
  have hd : HasDerivAt (fun c : ℝ => 4*c^2+1) (8*a) a := by
    convert (sq.const_mul 4).add_const 1 using 1; ring
  have curved := hn.div (hd.sqrt (by positivity)) (ne_of_gt rp)
  rw [show unary = (fun c : ℝ => 2*c^2+1) / (fun c : ℝ => Real.sqrt (4*c^2+1)) by rfl]
  convert curved using 1
  change 8*a^3/r^3 = (4*a*r-(2*a^2+1)*(8*a/(2*r)))/r^2
  field_simp
  nlinarith only [congrArg (fun y : ℝ => 4*a*y) rs]

/-- From terminal capacity one, a unary root adds the largest possible increment. -/
theorem unary_increment (a : ℝ) (ha : 1 ≤ a) :
    unary a - a ≤ 3 / Real.sqrt 5 - 1 ∧
    (unary a - a = 3 / Real.sqrt 5 - 1 ↔ a = 1) := by
  have decreasing : StrictAntiOn (fun a : ℝ => unary a-a) (Set.Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 1)
    · intro x _
      exact ((unary_derivative x).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
    · intro x hx
      have xpos : 0 < x := lt_of_lt_of_le (by norm_num) (interior_subset hx)
      have hd : HasDerivAt (fun a : ℝ => unary a-a)
          (8*x^3/(Real.sqrt (4*x^2+1))^3-1) x :=
        (unary_derivative x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      change 8*x^3/(Real.sqrt (4*x^2+1))^3 - 1 < 0
      apply sub_neg.mpr
      rw [div_lt_iff₀ (by positivity),one_mul]
      have lt : 2*x < Real.sqrt (4*x^2+1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
      have power := pow_lt_pow_left₀ lt (by positivity : 0 ≤ 2*x) (by decide : 3 ≠ 0)
      nlinarith only [power]
  have first : unary 1 - 1 = 3 / Real.sqrt 5 - 1 := by norm_num [unary]
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp [first]
  · have strict : unary a-a < unary 1-1 := decreasing (by simp) ha h
    rw [first] at strict
    exact ⟨strict.le,⟨fun eq => (ne_of_lt strict eq).elim,fun eq => (ne_of_gt h eq).elim⟩⟩

/-- Terminal attachments have unit capacity, and the unary increment lies in (0,1/2). -/
theorem increment_range : 0 < 3 / Real.sqrt 5 - 1 ∧ 3 / Real.sqrt 5 - 1 < 1/2 := by
  have h0 : 0 < Real.sqrt 5 := by positivity
  have h2 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : Real.sqrt 5 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  constructor
  · apply sub_pos.mpr
    exact (lt_div_iff₀ h0).2 (by linarith)
  · have h := (div_lt_iff₀ h0).2 (show (3:ℝ) < (3/2)*Real.sqrt 5 by linarith)
    linarith

/-- The node budget prioritizes terminals over extra unary operations. -/
theorem integer_budget (h t j r : ℕ) (hr : r ≤ 1) (nodes : 2*t+j ≤ 2*h+r)
    (d : ℝ) (d0 : 0 < d) (d1 : d < 1/2) :
    (t : ℝ) + (j : ℝ)*d ≤ (h : ℝ) + (r : ℝ)*d ∧
    ((t : ℝ) + (j : ℝ)*d = (h : ℝ) + (r : ℝ)*d ↔ t = h ∧ j = r) := by
  have th : t ≤ h := by omega
  let k := h-t
  have hsum : (h : ℝ) = (t : ℝ) + (k : ℝ) := by
    exact_mod_cast (show h = t+k by dsimp [k]; omega)
  have jbound : (j : ℝ) ≤ 2*(k : ℝ)+(r : ℝ) := by
    exact_mod_cast (show j ≤ 2*k+r by dsimp [k]; omega)
  have jm := mul_le_mul_of_nonneg_right jbound d0.le
  have mass := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ 1-2*d by linarith)
  constructor
  · nlinarith only [hsum,jm,mass]
  · constructor
    · intro eq
      have tz : t = h := by
        by_contra hne
        have kp : 0 < k := by dsimp [k]; omega
        have strict := mul_pos (show 0 < (k : ℝ) by exact_mod_cast kp) (show 0 < 1-2*d by linarith)
        nlinarith only [hsum,jm,strict,eq]
      subst t
      have same : ((j : ℝ)-(r : ℝ)) * d = 0 := by linarith
      have zero := (mul_eq_zero.mp same).resolve_right d0.ne'
      exact ⟨rfl, by exact_mod_cast sub_eq_zero.mp zero⟩
    · rintro ⟨rfl,rfl⟩
      rfl

private theorem unary_ge_one (a : ℝ) : 1 ≤ unary a := by
  unfold unary
  rw [le_div_iff₀ (by positivity),one_mul, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [sq_nonneg (a^2)]⟩

private theorem reduced_ge_one (T : ReducedSkeleton) : 1 ≤ T.capacity := by
  induction T with
  | terminal => rfl
  | oneChild t ih => exact unary_ge_one _
  | twoChildren a b ha hb =>
    change 1 ≤ a.capacity+b.capacity
    linarith

private theorem reduced_count (T : ReducedSkeleton) : T.nodes + 1 = 2*T.terminals + T.unaryNodes := by
  induction T with
  | terminal => rfl
  | oneChild t ih =>
    simp only [ReducedSkeleton.nodes,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes]
    omega
  | twoChildren a b ha hb =>
    simp only [ReducedSkeleton.nodes,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes]
    omega

private theorem reduced_capacity_bound (T : ReducedSkeleton) :
    T.capacity ≤ (T.terminals : ℝ) + (T.unaryNodes : ℝ)*(3/Real.sqrt 5-1) := by
  induction T with
  | terminal => simp [ReducedSkeleton.capacity,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes]
  | oneChild t ih =>
    have inc := (unary_increment t.capacity (reduced_ge_one t)).1
    simp only [ReducedSkeleton.capacity,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes, Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    linarith
  | twoChildren a b ha hb =>
    simp only [ReducedSkeleton.capacity,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes,Nat.cast_add,
      add_mul]
    linarith

private def extend (seed : ReducedSkeleton) : ℕ → ReducedSkeleton
  | 0 => seed
  | k+1 => .twoChildren .terminal (extend seed k)

private theorem extend_nodes (seed : ReducedSkeleton) (k : ℕ) :
    (extend seed k).nodes = seed.nodes+2*k := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    simp only [extend,ReducedSkeleton.nodes,ih]
    omega

private theorem extend_capacity (seed : ReducedSkeleton) (k : ℕ) :
    (extend seed k).capacity = seed.capacity+(k : ℝ) := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    simp only [extend,ReducedSkeleton.capacity,ih,Nat.cast_succ]
    ring

/-- The largest capacity of a reduced skeleton of the given budget is the parity formula. -/
theorem reduced_sharp_capacity (q : ℕ) (hq : 1 ≤ q) :
    IsGreatest (reducedCapacities q) (sharpC q) := by
  let k := (q-1)/2
  have shapes : q=2*k+1 ∨ q=2*k+2 := by dsimp [k]; omega
  let d := 3/Real.sqrt 5-1
  have d0 : 0 < d := increment_range.1
  have d1 : d < 1/2 := increment_range.2
  rcases shapes with odd | even
  · have sharp : sharpC q = ((k+1 : ℕ) : ℝ) := by
      simp [sharpC, show q%2=1 by omega, show (q+1)/2=k+1 by omega]
    constructor
    · refine ⟨extend .terminal k, ?_, ?_⟩
      · rw [extend_nodes]
        change 1+2*k ≤ q
        omega
      · rw [extend_capacity,sharp,Nat.cast_add,Nat.cast_one]
        change 1+(k : ℝ) = (k : ℝ)+1
        ring
    · rintro c ⟨T,hT,rfl⟩
      have nodes : 2*T.terminals+T.unaryNodes ≤ 2*(k+1)+0 := by
        rw [← reduced_count]
        omega
      have bound := (integer_budget (k+1) T.terminals T.unaryNodes 0 (by decide) nodes d d0 d1).1
      rw [sharp]
      exact (reduced_capacity_bound T).trans (by simpa using bound)
  · have sharp : sharpC q = ((k+1 : ℕ) : ℝ)+d := by
      simp [sharpC, show q%2=0 by omega, show q/2=k+1 by omega, d]
    constructor
    · refine ⟨extend (.oneChild .terminal) k, ?_, ?_⟩
      · rw [extend_nodes]
        change 2+2*k ≤ q
        omega
      · rw [extend_capacity,sharp,Nat.cast_add,Nat.cast_one]
        change unary 1+(k : ℝ) = (k : ℝ)+1+d
        norm_num [unary,d]
        ring
    · rintro c ⟨T,hT,rfl⟩
      have nodes : 2*T.terminals+T.unaryNodes ≤ 2*(k+1)+1 := by
        rw [← reduced_count]
        omega
      have bound := (integer_budget (k+1) T.terminals T.unaryNodes 1 (by decide) nodes d d0 d1).1
      rw [sharp]
      exact (reduced_capacity_bound T).trans (by simpa using bound)

/-- Exact numerical checks at the first two positive-resolution ratios. -/
theorem initial_ratios : ratio 2 = 4/27 ∧ ratio 3 = 1/4 := by
  constructor
  · norm_num [ratio,sharpC]
    have hp : 0 < Real.sqrt 5 := by positivity
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    field_simp
    nlinarith
  · norm_num [ratio,sharpC]

open Filter
open scoped Topology

private theorem correction_limit :
    Tendsto (fun n : ℕ => (n : ℝ)^3 / ((n : ℝ)*(n-1)*(n-2))) atTop (𝓝 1) := by
  have inverse : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let F := fun x : ℝ => ((1-x)*(1-2*x))⁻¹
  have cont : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := norm_num)
  have he : F 0 = 1 := by norm_num [F]
  have comp := cont.tendsto.comp inverse
  rw [he] at comp
  refine comp.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have nr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (n : ℝ) ≠ 0 := by linarith
  have n1 : (n : ℝ)-1 ≠ 0 := by linarith
  have n2 : (n : ℝ)-2 ≠ 0 := by linarith
  change ((1-(n : ℝ)⁻¹)*(1-2*(n : ℝ)⁻¹))⁻¹ = _
  field_simp

/-- The finite-profile inequalities imply both the infimum and the limiting constant. -/
theorem sharp_absolute (q : ℕ)
    (sandwich : ∀ n : ℕ, q < n → ratio q ≤ fraction n q ∧
      fraction n q ≤ ratio q * (n : ℝ)^3 / ((n : ℝ)*(n-1)*(n-2))) :
    sInf {z : ℝ | ∃ n > q, fraction n q=z} = ratio q ∧
    Tendsto (fun n => fraction n q) atTop (𝓝 (ratio q)) := by
  have upper := tendsto_const_nhds.mul (a := ratio q) correction_limit
  have upper' : Tendsto (fun n : ℕ => ratio q * (n : ℝ)^3 / ((n : ℝ)*(n-1)*(n-2))) atTop
      (𝓝 (ratio q)) := by simpa only [mul_div_assoc,mul_one] using upper
  have eventually : ∀ᶠ n : ℕ in atTop, q < n := eventually_gt_atTop q
  have lim : Tendsto (fun n => fraction n q) atTop (𝓝 (ratio q)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper'
      (eventually.mono fun n h => (sandwich n h).1)
      (eventually.mono fun n h => (sandwich n h).2)
  let S : Set ℝ := {z : ℝ | ∃ n > q, fraction n q = z}
  have lower : ratio q ∈ lowerBounds S := by
    rintro _ ⟨n,hn,rfl⟩
    exact (sandwich n hn).1
  have witness {n : ℕ} (hn : q < n) : fraction n q ∈ S := ⟨n,hn,rfl⟩
  have nonempty : S.Nonempty := ⟨fraction (q+1) q,witness (by omega)⟩
  refine ⟨le_antisymm ?_ (le_csInf nonempty lower),lim⟩
  exact ge_of_tendsto lim (eventually.mono fun _ hn => csInf_le ⟨ratio q,lower⟩ (witness hn))

private theorem reduced_one (T : ReducedSkeleton) (h : T.capacity = 1) : T = .terminal := by
  cases T with
  | terminal => rfl
  | oneChild t =>
    have ap : 0 < t.capacity := lt_of_lt_of_le (by norm_num) (reduced_ge_one t)
    have hu : 1 < unary t.capacity := by
      unfold unary
      rw [lt_div_iff₀ (by positivity),one_mul]
      apply (Real.sqrt_lt (by positivity) (by positivity)).2
      have power : 0 < t.capacity^2 * t.capacity^2 := by positivity
      nlinarith only [power]
    change unary t.capacity = 1 at h
    linarith
  | twoChildren a b =>
    have ha := reduced_ge_one a
    have hb := reduced_ge_one b
    change a.capacity+b.capacity = 1 at h
    linarith

private theorem reduced_unary_shape (T : ReducedSkeleton)
    (eq : T.capacity = (T.terminals : ℝ) + (T.unaryNodes : ℝ)*(3/Real.sqrt 5-1)) :
    T.unaryAtTerminal := by
  induction T with
  | terminal => trivial
  | oneChild t ih =>
    have bound := reduced_capacity_bound t
    have inc := unary_increment t.capacity (reduced_ge_one t)
    simp only [ReducedSkeleton.capacity,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul] at eq
    have inc_eq : unary t.capacity - t.capacity = 3/Real.sqrt 5-1 := by linarith [inc.1]
    exact reduced_one t (inc.2.mp inc_eq)
  | twoChildren a b ha hb =>
    have al := reduced_capacity_bound a
    have bl := reduced_capacity_bound b
    simp only [ReducedSkeleton.capacity,ReducedSkeleton.terminals,ReducedSkeleton.unaryNodes,Nat.cast_add,
      add_mul] at eq
    exact ⟨ha (by linarith),hb (by linarith)⟩

/-- A maximizing reduced skeleton fills the budget and has the asserted unary geometry. -/
theorem reduced_equality (q : ℕ) (T : ReducedSkeleton)
    (size : T.nodes ≤ q) (optimal : T.capacity = sharpC q) :
    T.nodes = q ∧ T.terminals = (q+1)/2 ∧ T.unaryNodes = (q+1)%2 ∧ T.unaryAtTerminal := by
  let h := (q+1)/2
  let r := (q+1)%2
  let d := 3/Real.sqrt 5-1
  have split : q+1 = 2*h+r := by dsimp [h,r]; omega
  have rlim : r ≤ 1 := by dsimp [r]; omega
  have eqSharp : sharpC q = (h : ℝ)+(r : ℝ)*d := by
    rcases Nat.mod_two_eq_zero_or_one q with even | odd
    · have e : r = 1 := by dsimp [r]; omega
      simp [sharpC,even,e,show q/2=h by dsimp [h]; omega,d]
      ring
    · have e : r = 0 := by dsimp [r]; omega
      simp [sharpC,odd,e,h]
  have relation := reduced_count T
  have nn : 2*T.terminals+T.unaryNodes ≤ 2*h+r := by omega
  have bud := integer_budget h T.terminals T.unaryNodes r rlim nn d increment_range.1 increment_range.2
  have cap := reduced_capacity_bound T
  have sum_eq : (T.terminals : ℝ)+(T.unaryNodes : ℝ)*d = (h : ℝ)+(r : ℝ)*d := by
    have value : T.capacity = (h : ℝ)+(r : ℝ)*d := optimal.trans eqSharp
    change T.capacity ≤ (T.terminals : ℝ)+(T.unaryNodes : ℝ)*d at cap
    linarith [bud.1]
  obtain ⟨term,unaryCount⟩ := bud.2.mp sum_eq
  have shape := reduced_unary_shape T (by rw [optimal,eqSharp,← sum_eq])
  exact ⟨by omega,term,unaryCount,shape⟩

end SharpSmall
