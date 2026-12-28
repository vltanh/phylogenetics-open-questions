module
public import Variational
@[expose] public section
noncomputable section
open Filter Topology LeafGrowth
namespace FiveLeaf

/-- Terminal masses may also be arbitrary positive reals. -/
inductive Weighted | tip (x : ℝ) | join (a b : Weighted)

def weight : Weighted → ℝ
  | .tip x => x
  | .join a b => weight a + weight b

def positive : Weighted → Prop
  | .tip x => 0<x
  | .join a b => positive a ∧ positive b

def objective (N : ℝ) : Weighted → ℝ
  | .tip x => base N x
  | .join a b => (N-(weight a+weight b))*(weight a)^2*(weight b)^2+objective N a+objective N b

def efficiency (w : Weighted) := 30*objective (weight w) w/(weight w)^5

theorem weight_pos {w : Weighted} (hw : positive w) : 0<weight w := by
  induction w with
  | tip => exact hw
  | join a b ha hb => exact add_pos (ha hw.1) (hb hw.2)

theorem real_small_subtree (w : Weighted) (hw : positive w) (N : ℝ) (small : 7*weight w≤6*N) :
    objective N w ≤ base N (weight w) := by
  induction w with
  | tip => exact le_rfl
  | join a b ha hb =>
    change 7*(weight a+weight b)≤6*N at small
    have pa := weight_pos hw.1
    have pb := weight_pos hw.2
    have ac := ha hw.1 (by linarith)
    have bc := hb hw.2 (by linarith)
    have g := gain_nonpos pa.le pb.le small
    have id := gain_identity N (weight a) (weight b)
    simp only [objective,weight]; linarith

/-- A concrete seed with k+1 distinct leaves. Its internal shape is immaterial to the limit. -/
def seed : ℕ → Tree
  | 0 => .leaf
  | k+1 => .node .leaf (seed k)
@[simp] theorem mass_seed (k : ℕ) : mass (seed k)=(k:ℝ)+1 := by induction k <;> simp [seed, *];ring

def rounding (k : ℕ) : Weighted → Plan
  | .tip x => .block (seed ⌊((k:ℝ)+1)*x⌋₊)
  | .join a b => .fork (rounding k a) (rounding k b)

def scale (k : ℕ) : ℝ := (k:ℝ)+1
theorem scale_pos (k : ℕ) : 0<scale k := by unfold scale; positivity

theorem rounded_tip (x : ℝ) (hx : 0≤x) :
    Tendsto (fun k => ((⌊(scale k)*x⌋₊:ℝ)+1)/scale k) atTop (𝓝 x) := by
  have lo := tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))
  have hi : Tendsto (fun k : ℕ => x+1/scale k) atTop (𝓝 x) := by
    simpa [scale] using lo.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply lo.squeeze' hi (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
  · rw [le_div_iff₀ (scale_pos _)]
    linarith [Nat.lt_floor_add_one (scale k*x)]
  · rw [div_le_iff₀ (scale_pos _)]
    have eq : (x+1/scale k)*scale k=x*scale k+1 := by have := (scale_pos k).ne';field_simp
    rw [eq]; linarith [Nat.floor_le (mul_nonneg (scale_pos k).le hx)]

theorem rounded_weight (w : Weighted) (hw : positive w) :
    Tendsto (fun k => size (rounding k w)/scale k) atTop (𝓝 (weight w)) := by
  induction w with
  | tip x => simpa [weight,rounding,scale] using rounded_tip x hw.le
  | join a b ha hb =>
    simpa [rounding,weight,add_div] using (ha hw.1).add (hb hw.2)

theorem rounded_objective (w : Weighted) (hw : positive w) {f : ℕ → ℝ} {N : ℝ}
    (lim : Tendsto f atTop (𝓝 N)) :
    Tendsto (fun k => value (scale k*f k) (rounding k w)/(scale k)^5) atTop (𝓝 (objective N w)) := by
  induction w with
  | tip x =>
    have h := rounded_weight (.tip x) hw
    change Tendsto (fun k => size (rounding k (.tip x))/scale k) atTop (𝓝 x) at h
    have s := ((lim.mul (h.pow 4)).div_const 14).sub ((h.pow 5).div_const 15)
    apply Filter.Tendsto.congr _ s
    intro k
    simp [rounding,value,base,scale] ; field_simp
  | join a b ha hb =>
    have sa := rounded_weight a hw.1
    have sb := rounded_weight b hw.2
    have total := ((((lim.sub (sa.add sb)).mul (sa.pow 2)).mul (sb.pow 2)).add (ha hw.1)).add (hb hw.2)
    apply Filter.Tendsto.congr _ total
    intro k
    simp only [rounding,value]
    have sk := (scale_pos k).ne'
    field_simp

theorem rounded_efficiency (w : Weighted) (hw : positive w) :
    Tendsto (fun k => score (rounding k w)) atTop (𝓝 (efficiency w)) := by
  have hs := rounded_weight w hw
  have h := rounded_objective w hw hs
  have hf := (h.const_mul 30).div (hs.pow 5) (pow_ne_zero _ (weight_pos hw).ne')
  apply Filter.Tendsto.congr _ hf
  intro k
  change 30*(value (scale k*(size (rounding k w)/scale k)) (rounding k w)/(scale k)^5) /
    (size (rounding k w)/scale k)^5 = _
  have sk := (scale_pos k).ne'
  have sz := (size_pos (rounding k w)).ne'
  rw [mul_div_cancel₀ _ sk]
  unfold score;field_simp

theorem weighted_le (w : Weighted) (hw : positive w) : efficiency w ≤ inducibility :=
  le_of_tendsto (rounded_efficiency w hw) (Eventually.of_forall fun _ => score_le_inducibility _)

theorem eighth_gain (N s : ℝ) : gain N (s/8) (N-s/8) + gain N (7*s/8) (N-s) - gain N s (N-s) =
    s^3*(392*N^2-905*N*s+525*s^2)/4096 := by unfold gain;ring

theorem eighth_gain_pos (N : ℝ) {s : ℝ} (pos : 0<s) :
    0 < gain N (s/8) (N-s/8) + gain N (7*s/8) (N-s) - gain N s (N-s) := by
  rw [eighth_gain]
  have id : 1568*(392*N^2-905*N*s+525*s^2)=(784*N-905*s)^2+4175*s^2 := by ring
  have q : 0<392*N^2-905*N*s+525*s^2 := by nlinarith [sq_nonneg (784*N-905*s),sq_pos_of_pos pos]
  positivity

def refine (s : ℝ) (q : Weighted) : Weighted := .join (.tip (s/8)) (.join (.tip (7*s/8)) q)

theorem refinement_improves (s : ℝ) (q : Weighted) (pos : 0<s) (good : positive q) :
    efficiency (.join (.tip s) q) < efficiency (refine s q) := by
  let N := s+weight q
  have npos : 0<N := add_pos pos (weight_pos good)
  have ow : weight (.join (.tip s) q)=N := rfl
  have nw : weight (refine s q)=N := by simp only [refine,weight,N];ring
  have delta : objective N (refine s q)-objective N (.join (.tip s) q) =
      gain N (s/8) (N-s/8)+gain N (7*s/8) (N-s)-gain N s (N-s) := by
    simp only [objective,refine,weight,base,gain,N];ring
  unfold efficiency;rw [ow,nw]
  apply div_lt_div_of_pos_right _ (pow_pos npos 5)
  linarith [eighth_gain_pos N pos]

inductive RealSpine : Weighted → Prop
  | tip (x) : RealSpine (.tip x)
  | left (s) {q} (h : RealSpine q) : RealSpine (.join (.tip s) q)
  | right (s) {q} (h : RealSpine q) : RealSpine (.join q (.tip s))

theorem swap_value (a b : Weighted) : efficiency (.join a b)=efficiency (.join b a) := by
  unfold efficiency; simp only [weight,objective,add_comm (weight b) (weight a)];ring

theorem strict_finite_spine (w : Weighted) (pos : positive w) (sp : RealSpine w) :
    efficiency w < inducibility := by
  cases sp with
  | tip x =>
    change 0<x at pos
    let v := Weighted.join (.tip (x/8)) (.tip (7*x/8))
    have good : positive v := ⟨by change 0<x/8;positivity,by change 0<7*x/8;positivity⟩
    apply lt_of_lt_of_le _ (weighted_le v good)
    have gx : efficiency (.tip x)=1/7 := by simp only [efficiency,weight,objective,base];field_simp;ring
    have gy : efficiency v= 1/7+30*(1/8:ℝ)*(7/8)*(1/8-7/8)^2/21 := by
      simp only [v,efficiency,weight,objective,base]
      have xx : x/8+7*x/8=x := by ring
      rw [xx]; field_simp; ring
    rw [gx,gy];norm_num
  | left s h =>
    have hs : 0<s := pos.1
    exact (refinement_improves _ _ pos.1 pos.2).trans_le (weighted_le _ ⟨by change 0<s/8;positivity,
      by exact ⟨by change 0<7*s/8;have :=pos.1;positivity,pos.2⟩⟩)
  | right s h =>
    have hs : 0<s := pos.2
    rw [swap_value];exact (refinement_improves _ _ pos.2 pos.1).trans_le (weighted_le _ ⟨by change 0<s/8;have:=pos.2;positivity,
      by exact ⟨by change 0<7*s/8;have :=pos.2;positivity,pos.1⟩⟩)

end FiveLeaf
