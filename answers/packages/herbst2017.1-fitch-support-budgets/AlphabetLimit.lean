import AlphabetTails

namespace SupportBudgets
open Filter

noncomputable def depthScale (d x : ℕ) : ℝ := d+(x:ℝ)/(2:ℝ)^d

/-- Pointwise alphabet bounds on the full dyadic interval of tip budgets. -/
theorem scale_bounds (p d x : ℕ) (hp : 0<p) (hx : x<2^d) :
    p*depthScale d x < (height (2*p) (2^d+x-1) : ℝ)+1 ∧
    (height (2*p) (2^d+x-1) : ℝ) ≤ (p+1/2)*depthScale d x := by
  let H := height (2*p) (2^d+x-1)
  have pos : (0:ℕ)<2^d := pow_pos (by decide) _
  have posR : (0:ℝ)<2^d := by positivity
  have lo : (p:ℝ)*d+((p*x/2^d:ℕ):ℝ) ≤ H := by exact_mod_cast dyadic_lower p d x hp hx
  have key : p*x < (p*x/2^d+1)*2^d := by
    have back := Nat.mod_add_div (p*x) (2^d)
    have rem := Nat.mod_lt (p*x) pos
    rw [Nat.add_mul,one_mul,Nat.mul_comm (p*x/2^d)]; omega
  have trunc : (p:ℝ)*x < ((((p*x/2^d:ℕ):ℝ)+1)*(2:ℝ)^d) := by exact_mod_cast key
  have hi := supporting_upper (2*p) (2^d+x-1) d
  rw [show 2^d+x-1+1=2^d+x by omega] at hi
  have upper : 2*(2:ℝ)^d*H+(2*p+1)*(2:ℝ)^d ≤
      (2*p+1)*((d:ℝ)*(2:ℝ)^d+((2:ℝ)^d+x)) := by exact_mod_cast hi
  change p*depthScale d x < (H:ℝ)+1 ∧ (H:ℝ) ≤ (p+1/2)*depthScale d x
  unfold depthScale
  have scaledDepth : ((d:ℝ)+(x:ℝ)/(2:ℝ)^d)*(2:ℝ)^d = (d:ℝ)*(2:ℝ)^d+x := by
    rw [add_mul,div_mul_cancel₀ _ posR.ne']
  constructor
  · apply (lt_of_mul_lt_mul_right (a:=(2:ℝ)^d) _ posR.le)
    have scaled := mul_le_mul_of_nonneg_right lo posR.le
    rw [mul_assoc (p:ℝ),scaledDepth]
    nlinarith only [scaled,trunc]
  · apply (le_of_mul_le_mul_right (a:=(2:ℝ)^d) _ posR)
    rw [mul_assoc ((p:ℝ)+1/2),scaledDepth]
    nlinarith only [upper]

theorem floor_bounds (p d x : ℕ) (hp : 0<p) (hx : x<2^d) :
    ⌊p*depthScale d x⌋₊ ≤ height (2*p) (2^d+x-1) ∧
    height (2*p) (2^d+x-1) ≤ ⌊(p+1/2)*depthScale d x⌋₊ := by
  obtain ⟨lo,hi⟩ := scale_bounds p d x hp hx
  refine ⟨Nat.lt_succ_iff.mp ((Nat.floor_lt ?_).mpr ?_),Nat.le_floor hi⟩
  · unfold depthScale; positivity
  · simpa only [Nat.cast_succ] using lo

/-- The limit is over all positive integer half-alphabet sizes. -/
theorem alphabet_limit (d x : ℕ) (hx : x<2^d) :
    Tendsto (fun p : ℕ => (height (2*p) (2^d+x-1) : ℝ)/p) atTop (nhds (depthScale d x)) := by
  let L := depthScale d x
  have lower : Tendsto (fun p : ℕ => L-1/(p:ℝ)) atTop (nhds L) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=L)).sub (tendsto_const_div_atTop_nhds_zero_nat 1))
  have upper : Tendsto (fun p : ℕ => L+(L/2)/(p:ℝ)) atTop (nhds L) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x:=L)).add (tendsto_const_div_atTop_nhds_zero_nat (L/2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with p pos
    have pp : 0<(p:ℝ) := by exact_mod_cast pos
    obtain ⟨lo,_⟩ := scale_bounds p d x (by omega) hx
    change L - 1/(p:ℝ) ≤ _
    apply (le_div_iff₀ pp).2
    rw [sub_mul,div_mul_cancel₀ _ pp.ne']
    dsimp [L]; linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with p pos
    have pp : 0<(p:ℝ) := by exact_mod_cast pos
    have hi := (scale_bounds p d x (by omega) hx).2
    apply (div_le_iff₀ pp).2
    rw [add_mul,div_mul_cancel₀ _ pp.ne']
    dsimp [L]; linarith

private theorem coeff_nonpos (a b C : ℝ) (T : ℕ)
    (bound : ∀ n : ℕ, T ≤ n → a*n+b ≤ C) : a ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (T : ℝ) ((C-b)/a))
  have leT : (T : ℝ) ≤ n := ((le_max_left ..).trans_lt hn).le
  have nT : T ≤ n := by exact_mod_cast leT
  have gap := (div_lt_iff₀ pos).mp ((le_max_right ..).trans_lt hn)
  linarith [bound n nT]

/-- The offset from the dyadic slope is exactly constant past the uniform start. -/
theorem residue_stability (d x r : ℕ) (hx : x < 2^d) (hr : 0 < r) :
    let k := 2^d+x-1
    let D := 2^k
    ∃ c : ℝ, ∀ t : ℕ, (2*r+1)*k+1 ≤ t →
      (height (2*(r+D*t)) k : ℝ) - (r+D*t : ℕ)*depthScale d x = c := by
  dsimp only
  let k := 2^d+x-1
  let D := 2^k
  let T := (2*r+1)*k+1
  let L := depthScale d x
  change ∃ c : ℝ, ∀ t : ℕ, T ≤ t → (height (2*(r+D*t)) k : ℝ) - (r+D*t : ℕ)*L = c
  obtain ⟨a,b,_,tail⟩ := effective_tail r k k le_rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at tail
  have line (t : ℕ) (ht : T ≤ t) : (height (2*(r+D*t)) k : ℝ) = (a:ℝ)*t+b := by
    exact_mod_cast tail t ht
  have pair (t : ℕ) (ht : T ≤ t) :
      ((a:ℝ)-D*L)*t+(b-r*L) ≤ L/2 ∧
      (-((a:ℝ)-D*L))*t+(r*L-b) ≤ 1 := by
    obtain ⟨lo,hi⟩ := scale_bounds (r+D*t) d x (by omega) hx
    change ((r+D*t:ℕ):ℝ)*L < (height (2*(r+D*t)) k : ℝ)+1 at lo
    change (height (2*(r+D*t)) k : ℝ) ≤ (((r+D*t:ℕ):ℝ)+1/2)*L at hi
    rw [line t ht] at lo hi
    push_cast at lo hi
    constructor <;> nlinarith only [lo,hi]
  have up := coeff_nonpos _ _ _ T (fun t ht => (pair t ht).1)
  have down := coeff_nonpos _ _ _ T (fun t ht => (pair t ht).2)
  have slope : (a:ℝ) = D*L := by linarith
  refine ⟨b-r*L,fun t ht => ?_⟩
  rw [line t ht,slope]
  push_cast
  ring

end SupportBudgets
