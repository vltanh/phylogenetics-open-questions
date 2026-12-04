module
public import FastFlank.Variation
import all FastFlank.LengthLaws
import all FastFlank.Variation
/-! Substring separation and the growing-flank limit for the three-zone TKF91 model. -/

public noncomputable section
namespace FastFlank

open Filter NormedSpace
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator

private theorem growingN_pos (n : ℕ) : 0 < growingN n := by
  unfold growingN
  positivity

private theorem growingFastClock_pos (n : ℕ) : 0 < growingFastClock n := by
  have lower : Real.exp 1 < growingN n := Real.exp_one_lt_three.trans_le (by
    unfold growingN
    have nn : 0 ≤ (n:ℝ) := by positivity
    linarith)
  have logOne : 1 < Real.log (growingN n) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) lower
  unfold growingFastClock
  exact mul_pos (by linarith [growingN_pos n]) (Real.log_pos logOne)

theorem growing_flanks_joint_limit
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (ht : t.Valid) (hp : p.Valid) :
    Filter.Tendsto (fun n : ℕ =>
      let q := setMean p (growingN n)
      let f := zoneMass t q (growingFastClock n)
      let g := independentZone q
      tv (fun x : LeafWords A k × LeafWords A k => f x.1 * f x.2)
        (fun x : LeafWords A k × LeafWords A k => g x.1 * g x.2))
      Filter.atTop (nhds 0) := by
  let clocks (m : ℕ) : ℝ := ((m:ℝ)+1) * Real.log (Real.log (max (m:ℝ) 3))
  have clockPositive (m : ℕ) : 0 < clocks m := by
    have below : Real.exp 1 < max (m:ℝ) 3 := Real.exp_one_lt_three.trans_le (le_max_right _ _)
    have logOne : 1 < Real.log (max (m:ℝ) 3) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) below
    exact mul_pos (by positivity) (Real.log_pos logOne)
  have fLarge : Tendsto (fun m : ℕ => clocks m/((m:ℝ)+1)) atTop atTop := by
    have ll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    apply ll.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with m m3
    have h : (3:ℝ) ≤ m := by exact_mod_cast m3
    simp [clocks, max_eq_left h, (show (m:ℝ)+1 ≠ 0 by positivity)]
  have branch := (longFlankCriterion_fromWordBounds t p clocks ht hp clockPositive).2 fLarge
  have shift : Tendsto (fun n : ℕ => n+3) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m mm
    omega
  let q (n : ℕ) := setMean p (growingN n)
  let P (n : ℕ) := zoneMass t (q n) (growingFastClock n)
  let Q (n : ℕ) := independentZone (k:=k) (q n)
  have converted : Tendsto (fun n => tv (P n) (Q n)) atTop (𝓝 0) := by
    have moved := branch.comp shift
    convert moved using 1
    funext n
    have three : (3:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ n+3 by omega)
    simp [P, Q, q, clocks, growingN, growingFastClock, Nat.cast_add]
  change Tendsto (fun n => tv (productLaw (P n) (P n)) (productLaw (Q n) (Q n))) atTop (𝓝 0)
  apply squeeze_zero' (g := fun n => tv (P n) (Q n) + tv (P n) (Q n))
  · exact Eventually.of_forall (fun _ => div_nonneg (tsum_nonneg (fun _ => abs_nonneg _)) (by norm_num))
  · refine Eventually.of_forall (fun n => ?_)
    have valid := setMean_valid p hp (growingN n) (growingN_pos n)
    have pp : IsProbability (P n) := ⟨zoneMass_nonnegative t _ _ ht valid (growingFastClock_pos n).le,
      zoneMass_hasSum t _ _ ht valid (growingFastClock_pos n).le⟩
    have qp : IsProbability (Q n) := independentZone_probability _ valid t ht
    exact tv_product _ _ _ _ pp qp pp qp
  · simpa using converted.add converted

def generatorShift {A : Type} [Fintype A] (p : Parameters A) :=
  ∑ a, |p.generator a a|

private theorem generatorShift_nonnegative {A : Type} [Fintype A] (p : Parameters A) :
    0 ≤ generatorShift p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- The diagonal matrix exponential retains at least the zero-step weight of
uniformization. -/
private theorem subst_diagonal_lower {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) :
    Real.exp (-(s*generatorShift p)) ≤ subst p s a a := by
  let shift := generatorShift p
  let M : Matrix A A ℝ := s • p.generator
  let K : Matrix A A ℝ := M + algebraMap ℝ _ (s*shift)
  have KSign (i j : A) : 0 ≤ K i j := by
    have limit : |p.generator i i| ≤ shift := Finset.single_le_sum
      (fun x _ => abs_nonneg (p.generator x x)) (Finset.mem_univ i)
    change 0 ≤ s*p.generator i j + (algebraMap ℝ (Matrix A A ℝ) (s*shift)) i j
    rw [Matrix.algebraMap_eq_diagonal]
    change 0 ≤ s*p.generator i j + (Matrix.diagonal (fun _ : A => s*shift)) i j
    by_cases eq : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, ← mul_add]
      exact mul_nonneg hs (by linarith [neg_abs_le (p.generator i i)])
    · rw [Matrix.diagonal_apply_ne _ eq,add_zero]
      exact mul_nonneg hs (hp.2.2.2.2.1 i j eq)
  have geometric (n : ℕ) (i j : A) : 0 ≤ (K^n) i j := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun b _ => mul_nonneg (ih i b) (KSign b j))
  have expLower : 1 ≤ (exp K) a a := by
    have h := entry_exponential_hasSum K a a
    have atZero := h.summable.le_tsum (0:ℕ) (fun n _ =>
      mul_nonneg (by positivity) (geometric n a a))
    simpa [Matrix.one_apply,h.tsum_eq] using atZero
  have decomposed : M = K + algebraMap ℝ _ (-(s*shift)) := by
    dsimp [K]
    rw [map_neg]
    abel
  have scalars : exp (algebraMap ℝ (Matrix A A ℝ) (-(s*shift))) =
      algebraMap ℝ (Matrix A A ℝ) (Real.exp (-(s*shift))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix A A ℝ) _).symm
  rw [subst_exponential]
  change Real.exp (-(s*shift)) ≤ (exp M) a a
  rw [decomposed, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),scalars,
    Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,mul_one,Matrix.smul_apply]
  change Real.exp (-(s*shift)) ≤ Real.exp (-(s*shift)) * (exp K) a a
  exact le_mul_of_one_le_right (Real.exp_nonneg _) expLower

private theorem beta_le_birth_time {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : rho p * emptyBlock p s ≤ p.birth*s := by
  let r := rho p
  let z := decay p s
  have range := rho_range p hp
  have zr := decay_range p hp s hs
  have dz : r*z ≤ r := mul_le_of_le_one_right range.1.le zr.2
  have top : 1-z ≤ (p.death-p.birth)*s := by
    dsimp [z,decay]
    linarith [Real.add_one_le_exp (-(p.death-p.birth)*s)]
  have tail : (1-r)*p.death = p.death-p.birth := by
    dsimp [r,rho]
    field_simp [(hp.1.trans hp.2.1).ne']
  have rd : r*p.death = p.birth := by
    dsimp [r,rho]
    field_simp [(hp.1.trans hp.2.1).ne']
  change r*((1-z)/(1-r*z)) ≤ _
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (mortality_denominator_pos p hp s hs)).2
  calc
    _ ≤ r * ((p.death-p.birth)*s) := mul_le_mul_of_nonneg_left top range.1.le
    _ = p.birth*s*(1-r) := by rw [← tail]; linear_combination rd * ((1-r)*s)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp.1.le hs)

private theorem mortal_singleton_diagonal {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) :
    (1-rho p*emptyBlock p s)*Real.exp (-s*(p.death+generatorShift p)) ≤ mortalBlock p s a [a] := by
  let beta := rho p*emptyBlock p s
  have sign : 0 ≤ 1-beta := sub_nonneg.mpr (beta_range p hp s hs).2.le
  have tail := mul_nonneg (mortality_replacement_nonneg p hp s hs) (hp.2.2.1 a)
  have expRelation : Real.exp (-s*(p.death+generatorShift p)) =
      Real.exp (-p.death*s)*Real.exp (-(s*generatorShift p)) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [expRelation]
  have full := mul_le_mul_of_nonneg_left (subst_diagonal_lower p hp s hs a) (Real.exp_nonneg (-p.death*s))
  have bound := full.trans (le_add_of_nonneg_right tail)
  have mulled := mul_le_mul_of_nonneg_left bound sign
  simpa [mortalBlock,letterMass] using mulled

private theorem descendant_diagonal {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    ((1-rho p*emptyBlock p s)*Real.exp (-s*(p.death+generatorShift p)))^x.length ≤
      mortalConvolution p s x x := by
  let b := (1-rho p*emptyBlock p s)*Real.exp (-s*(p.death+generatorShift p))
  have nonnegative : 0 ≤ b := mul_nonneg (sub_nonneg.mpr (beta_range p hp s hs).2.le)
    (Real.exp_nonneg _)
  induction x with
  | nil => simp [mortalConvolution]
  | cons a x ih =>
    have selected := Finset.single_le_sum
      (s := Finset.range ((a::x).length+1))
      (f := fun j => mortalBlock p s a ((a::x).take j) * mortalConvolution p s x ((a::x).drop j))
      (fun _ _ => mul_nonneg (mortalBlock_nonneg p hp s hs _ _)
        (mortalConvolution_nonneg p hp s hs _ _))
      (a := 1) (Finset.mem_range.mpr (by simp))
    have h : b*b^x.length ≤ mortalBlock p s a [a]*mortalConvolution p s x x :=
      mul_le_mul (mortal_singleton_diagonal p hp s hs a) ih (pow_nonneg nonnegative _)
        (mortalBlock_nonneg p hp s hs a _)
    have reduced : mortalBlock p s a [a]*mortalConvolution p s x x ≤ mortalConvolution p s (a::x) (a::x) := by
      simpa [mortalConvolution] using selected
    simpa [b,pow_succ'] using h.trans reduced

private theorem edge_diagonal_product {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    (1-rho p*emptyBlock p s)^(x.length+1) *
      Real.exp (-s*(p.death+generatorShift p)*(x.length:ℝ)) ≤ edge p s x x := by
  let d := 1-rho p*emptyBlock p s
  have dn : 0 ≤ d := sub_nonneg.mpr (beta_range p hp s hs).2.le
  have h := mul_le_mul_of_nonneg_left (descendant_diagonal p hp s hs x) dn
  have selected := Finset.single_le_sum
    (s := Finset.range (x.length+1))
    (f := fun j => immortalBlock p s (x.take j)*mortalConvolution p s x (x.drop j))
    (fun j _ => mul_nonneg (immortalBlock_nonneg p hp s hs _)
      (mortalConvolution_nonneg p hp s hs _ _))
    (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have reduced : d*mortalConvolution p s x x ≤ edge p s x x := by
    simpa [d,immortalBlock,letterMass,edge] using selected
  have total := h.trans reduced
  rw [mul_pow] at total
  rw [Real.exp_mul_natCast, pow_succ']
  simpa [d,mul_assoc] using total

private theorem bernoulli_loss (b : ℝ) (B : b ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    1-(1-b)^n ≤ (n:ℝ)*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have P : (1-b)^n ≤ 1 := (unit_pow ⟨sub_nonneg.mpr B.2,by linarith [B.1]⟩ n).2
    nlinarith [mul_nonneg (sub_nonneg.mpr P) B.1]

private theorem edge_no_change_bound {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    1 - edge p s x x ≤ s*((p.birth+p.death+generatorShift p)*(x.length:ℝ)+p.birth) := by
  let beta := rho p*emptyBlock p s
  let C := p.death+generatorShift p
  let W := (1-beta)^(x.length+1)
  let Z := Real.exp (-s*C*(x.length:ℝ))
  have B : beta ∈ Set.Icc (0:ℝ) 1 := ⟨(beta_range p hp s hs).1,(beta_range p hp s hs).2.le⟩
  have cP : 0 ≤ C := add_nonneg (hp.1.trans hp.2.1).le (generatorShift_nonnegative p)
  have wUnit : W ∈ Set.Icc (0:ℝ) 1 := unit_pow ⟨sub_nonneg.mpr B.2,by linarith [B.1]⟩ _
  have zUnit : Z ∈ Set.Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) cP) (by positivity))⟩
  have clean : W*Z ≤ edge p s x x := edge_diagonal_product p hp s hs x
  have u1 : 1-W ≤ ((x.length:ℝ)+1)*beta := by
    simpa [W,Nat.cast_add] using bernoulli_loss beta B (x.length+1)
  have u2 : 1-Z ≤ s*C*(x.length:ℝ) := by
    dsimp [Z]
    linarith [Real.add_one_le_exp (-s*C*(x.length:ℝ))]
  have ub := mul_le_mul_of_nonneg_left (beta_le_birth_time p hp s hs) (show 0 ≤ (x.length:ℝ)+1 by positivity)
  have additivity := mul_nonneg (sub_nonneg.mpr wUnit.2) (sub_nonneg.mpr zUnit.2)
  rw [add_assoc p.birth p.death (generatorShift p)]
  change 1-edge p s x x ≤ s*((p.birth+C)*(x.length:ℝ)+p.birth)
  nlinarith

private def edgeTimeSum {k : ℕ} : Tree k → ℝ
  | .leaf _ => 0
  | .branch sl l sr r => sl+sr+edgeTimeSum l+edgeTimeSum r

private theorem edgeTimeSum_nonnegative {k : ℕ} (t : Tree k) (ht : t.positiveTimes) :
    0 ≤ edgeTimeSum t := by
  induction t with
  | leaf i => exact le_rfl
  | branch sl l sr r lI rI =>
    obtain ⟨hl,hr,lp,rp⟩ := ht
    exact add_nonneg (add_nonneg (add_nonneg hl.le hr.le) (lI lp)) (rI rp)

private theorem loss_mul {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

private theorem tree_no_change_bound {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (ht : t.positiveTimes) (x : Word A) :
    1-treeFromWord p clock false (fun _ => x) t x ≤
      clock*edgeTimeSum t *
        ((p.birth+p.death+generatorShift p)*(x.length:ℝ)+p.birth) := by
  let rate := (p.birth+p.death+generatorShift p)*(x.length:ℝ)+p.birth
  let w : LeafWords A k := fun _ => x
  induction t with
  | leaf i => simp [treeFromWord,edgeTimeSum]
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,hl,hr⟩ := ht
    let L := treeFromWord p clock false w l x
    let R := treeFromWord p clock false w r x
    let eL := edge p (clock*sl) x x
    let eR := edge p (clock*sr) x x
    let LW := ∑' y, edge p (clock*sl) x y * treeFromWord p clock false w l y
    let RW := ∑' y, edge p (clock*sr) x y * treeFromWord p clock false w r y
    have eLP := edge_probability p hp (clock*sl) (mul_nonneg hc slP.le) x
    have eRP := edge_probability p hp (clock*sr) (mul_nonneg hc srP.le) x
    have obs_unit (sub : Tree k) (times : sub.positiveTimes) (y : Word A) :
        treeFromWord p clock false w sub y ∈ Set.Icc (0:ℝ) 1 := by
      rw [← observationWeight_read]
      have law := observation_probability p hp clock hc sub times y
      exact ⟨law.1 _, probability_le_one law _⟩
    have leftSelect : eL*L ≤ LW := by
      have term := bounded_weight_summable _ _ eLP (obs_unit l hl)
      exact term.le_tsum x (fun y _ => mul_nonneg (eLP.1 y) (obs_unit l hl y).1)
    have rightSelect : eR*R ≤ RW := by
      have term := bounded_weight_summable _ _ eRP (obs_unit r hr)
      exact term.le_tsum x (fun y _ => mul_nonneg (eRP.1 y) (obs_unit r hr y).1)
    have leftSign : 0 ≤ eL*L := mul_nonneg (eLP.1 x) (obs_unit l hl x).1
    have rightSign : 0 ≤ RW := tsum_nonneg (fun y => mul_nonneg (eRP.1 y) (obs_unit r hr y).1)
    have H : (eL*L)*(eR*R) ≤ LW*RW :=
      mul_le_mul leftSelect rightSelect (mul_nonneg (eRP.1 x) (obs_unit r hr x).1)
        (leftSign.trans leftSelect)
    have unfoldWeight : treeFromWord p clock false w (.branch sl l sr r) x = LW*RW := by
      have plain (t' : Tree k) (s : ℝ) (y : Word A) : branchWeight p false t' s x y = edge p s x y := by
        cases t' <;> rfl
      simp [treeFromWord, LW,RW,plain]
    have lossL := loss_mul (probability_le_one eLP x) (obs_unit l hl x).2
    have lossR := loss_mul (probability_le_one eRP x) (obs_unit r hr x).2
    have combo := loss_mul
      (unit_mul ⟨eLP.1 x,probability_le_one eLP x⟩ (obs_unit l hl x)).2
      (unit_mul ⟨eRP.1 x,probability_le_one eRP x⟩ (obs_unit r hr x)).2
    have bdL : 1-eL ≤ clock*sl*rate := edge_no_change_bound p hp (clock*sl) (mul_nonneg hc slP.le) x
    have bdR : 1-eR ≤ clock*sr*rate := edge_no_change_bound p hp (clock*sr) (mul_nonneg hc srP.le) x
    have bl : 1-L ≤ clock*edgeTimeSum l*rate := ihl hl
    have br : 1-R ≤ clock*edgeTimeSum r*rate := ihr hr
    change 1-treeFromWord p clock false w (.branch sl l sr r) x ≤
      clock*(sl+sr+edgeTimeSum l+edgeTimeSum r)*rate
    rw [unfoldWeight]
    nlinarith

private def observedCoreEvent {A : Type} {k : ℕ} (i j : Fin k) (h : ℕ) (w : LeafWords A k) : Prop :=
  w i = w j ∧ h ≤ (w i).length

private theorem coreEvent_in_raw {A : Type} {k : ℕ} (i j : Fin k) (h : ℕ)
    (z : SegmentedWords A k) (found : observedCoreEvent i j h (z 1)) :
    sharedSubstring h (concatZones z i,concatZones z j) := by
  obtain ⟨same,len⟩ := found
  refine ⟨(z 0 i).length, (z 0 j).length, ?_, ?_, ?_⟩
  · simp only [concatZones,List.length_append]
    omega
  · simp only [concatZones,List.length_append]
    rw [same] at len
    omega
  · have drops (q : Fin k) : (concatZones z q).drop (z 0 q).length = z 1 q ++ z 2 q := by
      simp [concatZones,List.append_assoc]
    simp only [drops]
    have bound : h ≤ (z 1 j).length := same ▸ len
    rw [List.take_append_of_le_length len,List.take_append_of_le_length bound,same]

private noncomputable def eventScore {X : Type} (event : X → Prop) (x : X) : ℝ :=
  if event x then 1 else 0

private theorem eventScore_unit {X : Type} (event : X → Prop) (x : X) :
    eventScore event x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases yes : event x <;> simp [eventScore,yes]

private theorem conditionalLeaf_probability {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid)
    (hc : 0 ≤ clock) (x : Word A) :
    IsProbability (fun w : LeafWords A k => treeFromWord p clock false w t x) := by
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  have moved := probability_equiv E (observationLaw p clock t x)
    (observation_probability p hp clock hc t ht.2.2.2 x)
  have spells : (fun w : LeafWords A k => treeFromWord p clock false w t x) =
      observationLaw p clock t x ∘ E := by
    funext w
    exact (observationWeight_read p clock false t w x).symm
  rw [spells]
  exact moved

private theorem segmented_isProbability {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    IsProbability (segmentedMass t m) := by
  let E := zonesEquiv (LeafWords A k)
  let p (j : Fin 3) := zoneMass t (m.params j) (m.clock j)
  have valid (j : Fin 3) : IsProbability (p j) :=
    ⟨zoneMass_nonnegative t _ _ ht (hm.1 j) (hm.2 j).le,
      zoneMass_hasSum t _ _ ht (hm.1 j) (hm.2 j).le⟩
  have form : segmentedMass t m = productLaw (p 0) (productLaw (p 1) (p 2)) ∘ E := by
    funext w
    change segmentedMass t m w = p 0 (w 0)*(p 1 (w 1)*p 2 (w 2))
    simp [segmentedMass,p,Fin.prod_univ_succ]
  rw [form]
  exact probability_equiv E _ (product_isProbability (p 0) _ (valid 0)
    (product_isProbability (p 1) (p 2) (valid 1) (valid 2)))

private theorem core_test_from_segmented {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid)
    (test : LeafWords A k → ℝ) (hTest : ∀ w, test w ∈ Set.Icc (0:ℝ) 1) :
    (∑' z, segmentedMass t m z * test (z 1)) =
      ∑' w, zoneMass t (m.params 1) (m.clock 1) w * test w := by
  let E := zonesEquiv (LeafWords A k)
  let p (j : Fin 3) := zoneMass t (m.params j) (m.clock j)
  let P (w : LeafWords A k) := p 1 w * test w
  have valid (j : Fin 3) : IsProbability (p j) :=
    ⟨zoneMass_nonnegative t _ _ ht (hm.1 j) (hm.2 j).le,
      zoneMass_hasSum t _ _ ht (hm.1 j) (hm.2 j).le⟩
  have mid : Summable P := bounded_weight_summable (p 1) test (valid 1) hTest
  have right := nonneg_product_hasSum P (p 2) (fun w => mul_nonneg ((valid 1).1 w) (hTest w).1)
    (valid 2).1 _ _ mid.hasSum (valid 2).2
  have both := nonneg_product_hasSum (p 0) (fun x : LeafWords A k × LeafWords A k => P x.1*p 2 x.2)
    (valid 0).1 (fun x => mul_nonneg
      (mul_nonneg ((valid 1).1 x.1) (hTest x.1).1) ((valid 2).1 x.2))
    _ _ (valid 0).2 right
  have converted := E.hasSum_iff.mpr both
  have eq (z : SegmentedWords A k) : segmentedMass t m z * test (z 1) =
      p 0 (E z).1 * (P (E z).2.1*p 2 (E z).2.2) := by
    change (∏ j, p j (z j))*test (z 1) = p 0 (z 0)*(P (z 1)*p 2 (z 2))
    simp only [Fin.prod_univ_three,P]
    ring
  simp_rw [eq]
  simpa only [one_mul,mul_one,Function.comp_def] using converted.tsum_eq

private theorem substring_test_from_segmented {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) (i j : Fin k) (h : ℕ) :
    substringMass h (pairMass i j (rawMass t m)) =
      ∑' z, segmentedMass t m z *
        eventScore (sharedSubstring h) (concatZones z i,concatZones z j) := by
  let test := eventScore (sharedSubstring h : Word A × Word A → Prop)
  have normalized := segmented_isProbability t m ht hm
  have p := pushforward_expectation concatZones (segmentedMass t m) (fun _ => 1)
    normalized.2.summable normalized.1 (fun _ => ⟨zero_le_one,le_rfl⟩)
  have rawS : HasSum (rawMass t m) 1 := by
    change HasSum (fun w => rawMass t m w) 1
    simpa [rawMass, normalized.2.tsum_eq] using p
  have rawNN (w : LeafWords A k) : 0 ≤ rawMass t m w := by
    unfold rawMass pushforward
    exact tsum_nonneg (fun z => by split; exact normalized.1 z; exact le_rfl)
  have pushed := pushforward_expectation (fun w : LeafWords A k => (w i,w j))
    (rawMass t m) test rawS.summable rawNN (eventScore_unit _)
  have inner := pushforward_expectation concatZones (segmentedMass t m)
    (fun w : LeafWords A k => test (w i,w j)) normalized.2.summable normalized.1
    (fun w => eventScore_unit _ _)
  have terms (x : Word A × Word A) :
      (if sharedSubstring h x then pairMass i j (rawMass t m) x else 0) =
        pairMass i j (rawMass t m) x * test x := by
    by_cases ev : sharedSubstring h x <;> simp [test,eventScore,ev]
  unfold substringMass
  simp_rw [terms]
  exact pushed.tsum_eq.trans inner.tsum_eq

private theorem stationary_word_length_mean {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    HasSum (fun x : Word A => stationary p x * (x.length:ℝ)) (rho p / (1-rho p)) := by
  let r := rho p
  have range := rho_range p hp
  have rs : ‖r‖ < 1 := by
    change |rho p| < 1
    rw [abs_of_nonneg range.1.le]
    exact range.2
  have base := (hasSum_coe_mul_geometric_of_norm_lt_one rs).mul_left (1-r)
  have eqDen : (1-r)*(r/(1-r)^2) = r/(1-r) := by
    have nonzero : 1-r ≠ 0 := (sub_pos.mpr range.2).ne'
    field_simp [nonzero]
  rw [eqDen] at base
  have derived := iidLength_hasSum p hp _ (fun n => mul_nonneg (sub_nonneg.mpr range.2.le)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg range.1.le n))) _ base
  have terms (w : Word A) :
      (1-r)*((w.length:ℝ)*r^w.length)*letterMass p w = stationary p w*(w.length:ℝ) := by
    change _ = (1-r)*r^w.length*letterMass p w*(w.length:ℝ)
    ring
  change HasSum (fun w : Word A => (1-r)*((w.length:ℝ)*r^w.length)*letterMass p w) _ at derived
  simpa only [terms] using derived

private theorem stationary_word_long {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) (h : ℕ) :
    HasSum (fun x : Word A => stationary p x * eventScore (fun x : Word A => h ≤ x.length) x)
      ((rho p)^h) := by
  let r := rho p
  let g (n : ℕ) := if h ≤ n then (1-r)*r^n else 0
  have range := rho_range p hp
  have geo := (hasSum_geometric_of_lt_one range.1.le range.2).mul_left ((1-r)*r^h)
  have val : (1-r)*r^h*(1-r)⁻¹ = r^h := by
    have nonzero : 1-r ≠ 0 := (sub_pos.mpr range.2).ne'
    field_simp [nonzero]
  rw [val] at geo
  have rest : HasSum (fun n => g (n+h)) (r^h) := by
    simpa [g,pow_add,mul_assoc,mul_comm,mul_left_comm] using geo
  have total := (hasSum_nat_add_iff h).1 rest
  have initial : (∑ i ∈ Finset.range h, g i) = 0 := by
    apply Finset.sum_eq_zero
    intro i mem
    simp [g, not_le_of_gt (Finset.mem_range.mp mem)]
  rw [initial,add_zero] at total
  have nonnegative (n : ℕ) : 0 ≤ g n := by
    unfold g
    split
    · exact mul_nonneg (sub_nonneg.mpr range.2.le) (pow_nonneg range.1.le _)
    · exact le_rfl
  have yes := iidLength_hasSum p hp g nonnegative _ total
  have terms (x : Word A) : g x.length*letterMass p x =
      stationary p x * eventScore (fun x : Word A => h ≤ x.length) x := by
    by_cases H : h ≤ x.length <;> simp [g,stationary,eventScore,H,r]
  simpa only [terms] using yes

private theorem core_observation_bound {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid)
    (hc : 0 ≤ clock) (i j : Fin k) (h : ℕ) :
    1-(∑' w, zoneMass t p clock w*eventScore (observedCoreEvent i j h) w) ≤
      1-(rho p)^h + clock*edgeTimeSum t *
        ((p.birth+p.death+generatorShift p)*(rho p/(1-rho p))+p.birth) := by
  let root := stationary p
  let wLaw (x : Word A) (w : LeafWords A k) := treeFromWord p clock false w t x
  let test (w : LeafWords A k) := eventScore (observedCoreEvent i j h) w
  let g (x : Word A) := ∑' w, wLaw x w * test w
  let Z (x : Word A) := eventScore (fun x : Word A => h ≤ x.length) x
  let L := p.birth+p.death+generatorShift p
  let time := clock*edgeTimeSum t
  have laws (x : Word A) : IsProbability (wLaw x) := conditionalLeaf_probability t p clock ht hp hc x
  have term (w : LeafWords A k) : test w ∈ Set.Icc (0:ℝ) 1 := eventScore_unit _ _
  have rows (x : Word A) : Summable (fun w => wLaw x w*test w) :=
    bounded_weight_summable (wLaw x) test (laws x) term
  have gunit (x : Word A) : g x ∈ Set.Icc (0:ℝ) 1 := expected_unit (wLaw x) (laws x) test term
  have mix := nonnegative_mix_hasSum root (fun x w => wLaw x w*test w) g
    (stationary_nonneg p hp) (fun x w => mul_nonneg ((laws x).1 w) (term w).1)
    gunit (stationary_word_hasSum p hp).summable (fun x => (rows x).hasSum)
  have termEq (w : LeafWords A k) :
      (∑' x, root x*(wLaw x w*test w)) = zoneMass t p clock w*test w := by
    unfold zoneMass
    simp_rw [← mul_assoc,tsum_mul_right]
    rfl
  have expectation := mix.tsum_eq
  simp_rw [termEq] at expectation
  have timeNN : 0 ≤ time := mul_nonneg hc (edgeTimeSum_nonnegative t ht.2.2.2)
  have Lnn : 0 ≤ L := add_nonneg (add_nonneg hp.1.le (hp.1.trans hp.2.1).le)
    (generatorShift_nonnegative p)
  have perRoot (x : Word A) : Z x-time*(L*(x.length:ℝ)+p.birth) ≤ g x := by
    by_cases ready : h ≤ x.length
    · let w : LeafWords A k := fun _ => x
      have enough : observedCoreEvent i j h w := ⟨rfl,ready⟩
      have atom := (rows x).le_tsum w (fun y _ => mul_nonneg ((laws x).1 y) (term y).1)
      have gsmall : wLaw x w ≤ g x := by
        change wLaw x w * test w ≤ g x at atom
        have one : test w = 1 := by simp [test,eventScore,enough]
        simpa only [one,mul_one] using atom
      have bd := tree_no_change_bound p hp clock hc t ht.2.2.2 x
      have sel : 1-wLaw x w ≤ time*(L*(x.length:ℝ)+p.birth) := bd
      have zOne : Z x = 1 := by simp [Z,eventScore,ready]
      rw [zOne]
      linarith
    · have zZero : Z x = 0 := by simp [Z,eventScore,ready]
      rw [zZero]
      exact (sub_nonpos.mpr (mul_nonneg timeNN
        (add_nonneg (mul_nonneg Lnn (by positivity)) hp.1.le))).trans (gunit x).1
  have mass := stationary_word_hasSum p hp
  have len := stationary_word_length_mean p hp
  have long := stationary_word_long p hp h
  have rateH := (((len.mul_left L).add (mass.mul_right p.birth)).mul_left time)
  have rateTerm (x : Word A) : time*(L*(root x*(x.length:ℝ))+root x*p.birth) =
      root x*(time*(L*(x.length:ℝ)+p.birth)) := by ring
  change HasSum (fun x : Word A => time*(L*(root x*(x.length:ℝ))+root x*p.birth)) _ at rateH
  simp_rw [rateTerm] at rateH
  rw [one_mul] at rateH
  have lower := long.sub rateH
  have bound := lower.summable.tsum_mono (bounded_weight_summable root g (stationary_probability p hp) gunit)
    (fun x => by
      change root x*Z x - root x*(time*(L*(x.length:ℝ)+p.birth)) ≤ root x*g x
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (perRoot x) (stationary_nonneg p hp x))
  rw [lower.tsum_eq, ← expectation] at bound
  linarith

private theorem raw_substring_loss_bound {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) (i j : Fin k) (h : ℕ) :
    let p := m.params 1
    1-substringMass h (pairMass i j (rawMass t m)) ≤
      1-(rho p)^h + m.clock 1*edgeTimeSum t *
        ((p.birth+p.death+generatorShift p)*(rho p/(1-rho p))+p.birth) := by
  let test := eventScore (observedCoreEvent (A := A) i j h)
  have normalized := segmented_isProbability t m ht hm
  have lhs := bounded_weight_summable (segmentedMass t m) (fun z => test (z 1)) normalized
    (fun _ => eventScore_unit _ _)
  have rhs := bounded_weight_summable (segmentedMass t m)
    (fun z => eventScore (sharedSubstring h) (concatZones z i,concatZones z j)) normalized
    (fun _ => eventScore_unit _ _)
  have compared := lhs.tsum_mono rhs (fun z => by
    apply mul_le_mul_of_nonneg_left _ (normalized.1 z)
    by_cases ev : observedCoreEvent i j h (z 1)
    · simp [test,eventScore,ev,coreEvent_in_raw i j h z ev]
    · simp [test,eventScore,ev]
      exact (eventScore_unit _ _).1)
  rw [core_test_from_segmented t m ht hm test (eventScore_unit _), ← substring_test_from_segmented t m ht hm i j h] at compared
  have bound := core_observation_bound t _ _ ht (hm.1 1) (hm.2 1).le i j h
  linarith

private theorem collision_range {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    collision p ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨a,b,ab,pa,pb⟩ := hletters
  have sign := hp.2.2.1
  have total := hp.2.2.2.1
  have unit (i : A) : p.pi i ≤ 1 := total ▸
    Finset.single_le_sum (f := p.pi) (fun j _ => sign j) (Finset.mem_univ i)
  have strict : p.pi a < 1 := by
    have mem : a ∈ (Finset.univ.erase b) := Finset.mem_erase.mpr ⟨ab,Finset.mem_univ _⟩
    have lower := Finset.single_le_sum (f := p.pi) (fun j _ => sign j) mem
    have split := Finset.sum_erase_add Finset.univ p.pi (Finset.mem_univ b)
    rw [total] at split
    linarith
  unfold collision
  constructor
  · have lower := Finset.single_le_sum (s := Finset.univ) (f := fun a => (p.pi a)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ a)
    exact (sq_pos_of_pos pa).trans_le lower
  · rw [← total]
    apply Finset.sum_lt_sum
    · intro i _
      nlinarith [mul_nonneg (sign i) (sub_nonneg.mpr (unit i))]
    · refine ⟨a,Finset.mem_univ _,?_⟩
      nlinarith [mul_pos pa (sub_pos.mpr strict)]

private theorem growingLog_pos (n : ℕ) : 0 < Real.log (growingN n) := by
  have lower : (1:ℝ) < growingN n := by
    unfold growingN
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact Real.log_pos lower

private theorem growingCoreMean_pos (n : ℕ) : 0 < growingCoreMean n :=
  sq_pos_of_pos (growingLog_pos n)

private theorem growingZones_valid {A : Type} [Fintype A]
    (p : Parameters A) (hp : p.Valid) (n : ℕ) : (growingZones p n).Valid := by
  constructor
  · intro j
    change (setMean p (if j = 1 then growingCoreMean n else growingN n)).Valid
    split
    · exact setMean_valid p hp _ (growingCoreMean_pos n)
    · exact setMean_valid p hp _ (growingN_pos n)
  · intro j
    change 0 < (if j = 1 then growingCoreClock n else growingFastClock n)
    split
    · exact div_pos one_pos (pow_pos (growingCoreMean_pos n) _)
    · exact growingFastClock_pos n

private theorem setMean_ratio {A : Type} (p : Parameters A) (m : ℝ) (hm : 0 < m) :
    1-rho (setMean p m) = 1/(m+1) ∧
    rho (setMean p m)/(1-rho (setMean p m)) = m := by
  have plus : 0 < m+1 := by linarith
  have first : 1-m/(m+1) = 1/(m+1) := by
    field_simp [plus.ne']
    ring
  change 1-(m/(m+1))/1 = 1/(m+1) ∧ (m/(m+1))/1/(1-(m/(m+1))/1) = m
  simp only [div_one]
  constructor
  · exact first
  · rw [first]
    field_simp [plus.ne']

private theorem growingLog_atTop : Tendsto (fun n : ℕ => Real.log (growingN n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (3:ℝ)
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem growing_true_substring_limit
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (i j : Fin k) (ht : t.Valid) (hp : p.Valid)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    Filter.Tendsto (fun n : ℕ =>
      substringMass (threshold p n) (pairMass i j (rawMass t (growingZones p n))))
      Filter.atTop (nhds 1) := by
  let ell := -Real.log (collision p)
  have ellP : 0 < ell := neg_pos.mpr (Real.log_neg (collision_range p hp hletters).1
    (collision_range p hp hletters).2)
  let candidate (n : ℕ) := substringMass (threshold p n) (pairMass i j (rawMass t (growingZones p n)))
  let rate (n : ℕ) := (3/ell)*(Real.log (growingN n))⁻¹ + (Real.log (growingN n))⁻¹^2
  let time (n : ℕ) := edgeTimeSum t *
    ((2+generatorShift p)*(growingCoreMean n)⁻¹ + (growingCoreMean n)⁻¹^2)
  have logInv := tendsto_inv_atTop_zero.comp growingLog_atTop
  have meanInv : Tendsto (fun n : ℕ => (growingCoreMean n)⁻¹) atTop (nhds 0) := by
    simpa [growingCoreMean,inv_pow] using logInv.pow 2
  have rateSmall : Tendsto rate atTop (nhds 0) := by
    simpa [rate] using (logInv.const_mul (3/ell)).add (logInv.pow 2)
  have timeSmall : Tendsto time atTop (nhds 0) := by
    simpa [time] using ((meanInv.const_mul (2+generatorShift p)).add (meanInv.pow 2)).const_mul (edgeTimeSum t)
  have nonnegative (n : ℕ) : 0 ≤ 1-candidate n := by
    have hm := growingZones_valid p hp n
    have event := expected_unit (segmentedMass t (growingZones p n))
      (segmented_isProbability t _ ht hm)
      (fun z => eventScore (sharedSubstring (threshold p n)) (concatZones z i,concatZones z j))
      (fun _ => eventScore_unit _ _)
    change 0 ≤ 1-substringMass (threshold p n) _
    rw [substring_test_from_segmented t _ ht hm i j]
    exact sub_nonneg.mpr event.2
  have bound (n : ℕ) : 1-candidate n ≤ rate n+time n := by
    let M := growingCoreMean n
    let u := Real.log (growingN n)
    let q := setMean p M
    let h := threshold p n
    have uP : 0 < u := growingLog_pos n
    have MP : 0 < M := growingCoreMean_pos n
    have plus : 0 < M+1 := by linarith
    have hLo : 0 ≤ 3*u/ell := by positivity
    have hHi : (h:ℝ) ≤ 3*u/ell+1 := (Nat.ceil_lt_add_one hLo).le
    have ratio := setMean_ratio p M MP
    have bern := bernoulli_loss (1-rho q) (by
      obtain ⟨lo,hi⟩ := rho_range q (setMean_valid p hp M MP)
      exact ⟨sub_nonneg.mpr hi.le,by linarith⟩) h
    rw [sub_sub_cancel, ratio.1, ← div_eq_mul_one_div] at bern
    have size : 1-(rho q)^h ≤ rate n := by
      change 1-(rho q)^h ≤ (3/ell)*u⁻¹+u⁻¹^2
      calc
        _ ≤ (h:ℝ)/(M+1) := bern
        _ ≤ (3*u/ell+1)/(M+1) := div_le_div_of_nonneg_right hHi plus.le
        _ ≤ (3*u/ell+1)/M := div_le_div_of_nonneg_left (by linarith) MP (by linarith)
        _ = _ := by
          change (3*u/ell+1)/u^2 = (3/ell)*u⁻¹+u⁻¹^2
          field_simp [uP.ne',ellP.ne']
    have H := raw_substring_loss_bound t _ ht (growingZones_valid p hp n) i j h
    change 1-candidate n ≤ 1-(rho q)^h + (1/M^2)*edgeTimeSum t*
      ((q.birth+q.death+generatorShift q)*(rho q/(1-rho q))+q.birth) at H
    have diag : generatorShift q = generatorShift p := rfl
    have b : q.birth ≤ 1 := by exact (setMean_valid p hp M MP).2.1.le
    have d : q.death = 1 := rfl
    have tt : 0 ≤ (1/M^2)*edgeTimeSum t := mul_nonneg (by positivity)
      (edgeTimeSum_nonnegative t ht.2.2.2)
    rw [ratio.2,diag,d] at H
    have clock : (1/M^2)*edgeTimeSum t*((q.birth+1+generatorShift p)*M+q.birth) ≤ time n := by
      calc
        _ ≤ (1/M^2)*edgeTimeSum t*((2+generatorShift p)*M+1) := by
          apply mul_le_mul_of_nonneg_left _ tt
          nlinarith [mul_nonneg (sub_nonneg.mpr b) MP.le]
        _ = _ := by
          change _ = edgeTimeSum t*((2+generatorShift p)*M⁻¹ + M⁻¹^2)
          field_simp [MP.ne']
    linarith
  have total : Tendsto (fun n => rate n+time n) atTop (nhds 0) := by
    simpa using rateSmall.add timeSmall
  have small : Tendsto (fun n => 1-candidate n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total nonnegative bound
  simpa [candidate] using (tendsto_const_nhds (x := (1:ℝ))).sub small

private theorem mixture_expected {X Y : Type} (prior : Law X) (kernel : X → Law Y)
    (hp : IsProbability prior) (hk : ∀ x, IsProbability (kernel x))
    (test : Y → ℝ) (bounds : ∀ y, test y ∈ Set.Icc (0:ℝ) 1) :
    (∑' y, mixture prior kernel y*test y) =
      ∑' x, prior x*(∑' y, kernel x y*test y) := by
  have rows (x : X) := bounded_weight_summable (kernel x) test (hk x) bounds
  have changeOrder := nonnegative_mix_hasSum prior (fun x y => kernel x y*test y) _ hp.1
    (fun x y => mul_nonneg ((hk x).1 y) (bounds y).1)
    (fun x => expected_unit _ (hk x) test bounds) hp.2.summable (fun x => (rows x).hasSum)
  have form (y : Y) : (∑' x, prior x*(kernel x y*test y)) = mixture prior kernel y*test y := by
    simp_rw [mixture,← mul_assoc,tsum_mul_right]
  simpa only [form] using changeOrder.tsum_eq

private theorem product_expected_fst {X Y : Type} (p : Law X) (q : Law Y)
    (hp : IsProbability p) (hq : IsProbability q)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑' w, productLaw p q w*f w.1) = ∑' x, p x*f x := by
  have result := nonneg_product_hasSum (fun x => p x*f x) q
    (fun x => mul_nonneg (hp.1 x) (hf x).1) hq.1 _ _
    (bounded_weight_summable p f hp hf).hasSum hq.2
  have eq (w : X × Y) : p w.1*f w.1*q w.2 = productLaw p q w*f w.1 := by
    unfold productLaw
    ring
  simpa only [eq,mul_one] using result.tsum_eq

private theorem product_expected_snd {X Y : Type} (p : Law X) (q : Law Y)
    (hp : IsProbability p) (hq : IsProbability q)
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    (∑' w, productLaw p q w*f w.2) = ∑' y, q y*f y := by
  have result := nonneg_product_hasSum p (fun y => q y*f y) hp.1
    (fun y => mul_nonneg (hq.1 y) (hf y).1) _ _
    hp.2 (bounded_weight_summable q f hq hf).hasSum
  simpa only [productLaw,mul_assoc,one_mul] using result.tsum_eq

private def readObservation {A : Type} {k : ℕ} (t : Tree k) (i : Fin k)
    (o : TreeObservations A t) : Word A := (observationAt i t o).getD []

private theorem branch_read_left {A : Type} {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (here : i ∈ l.labels) (o : TreeObservations A (.branch sl l sr r)) :
    readObservation (.branch sl l sr r) i o = readObservation l i o.1 := by
  have trueL := (observationAt_present l o.1 i).2 here
  unfold readObservation
  change (match observationAt i l o.1 with
    | some found => some found
    | none => observationAt i r o.2).getD [] = _
  cases h : observationAt i l o.1 with
  | none => simp [h] at trueL
  | some w => simp

private theorem branch_read_right {A : Type} {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (absent : i ∉ l.labels) (o : TreeObservations A (.branch sl l sr r)) :
    readObservation (.branch sl l sr r) i o = readObservation r i o.2 := by
  have falseL : ¬ (observationAt i l o.1).isSome := fun h => absent ((observationAt_present l o.1 i).1 h)
  unfold readObservation
  change (match observationAt i l o.1 with
    | some found => some found
    | none => observationAt i r o.2).getD [] = _
  cases h : observationAt i l o.1 with
  | none => simp
  | some w => simp [h] at falseL

private theorem stationary_observation_expected {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (ht : t.positiveTimes) (i : Fin k) (included : i ∈ t.labels)
    (test : Word A → ℝ) (hTest : ∀ w, test w ∈ Set.Icc (0:ℝ) 1) :
    (∑' x, stationary p x*(∑' o, observationLaw p clock t x o*test (readObservation t i o))) =
      ∑' x, stationary p x*test x := by
  induction t with
  | leaf j =>
    have eq : i = j := by simpa [Tree.labels] using included
    subst j
    apply tsum_congr
    intro x
    congr 1
    simp only [observationLaw,observationWeight,readObservation,observationAt,ite_true]
    change (∑' o : Word A, @ite ℝ (x = o) (Classical.propDecidable _) 1 0*test o) = test x
    rw [tsum_eq_single x]
    · simp
    · intro o ne
      simp [Ne.symm ne]
  | branch sl l sr r ihl ihr =>
    obtain ⟨sL,sR,hL,hR⟩ := ht
    have observed_after_edge (t' : Tree k) (positive : t'.positiveTimes) (s : ℝ) (sP : 0 ≤ s)
        (x : Word A) :
        (∑' o, afterEdge p clock s t' x o*test (readObservation t' i o)) =
          ∑' y, edge p (clock*s) x y*(∑' o, observationLaw p clock t' y o*test (readObservation t' i o)) :=
      mixture_expected _ _ (edge_probability p hp _ (mul_nonneg hc sP) x)
        (observation_probability p hp clock hc t' positive) _ (fun o => hTest _)
    by_cases left : i ∈ l.labels
    · have conditional (x : Word A) :
          (∑' o, observationLaw p clock (.branch sl l sr r) x o*test (readObservation (.branch sl l sr r) i o)) =
            ∑' o, afterEdge p clock sl l x o*test (readObservation l i o) := by
        simp_rw [observationLaw_branch,branch_read_left sl sr l r i left]
        exact product_expected_fst _ _ (afterEdge_probability p hp clock sl hc sL.le l hL x)
          (afterEdge_probability p hp clock sr hc sR.le r hR x) _ (fun _ => hTest _)
      simp_rw [conditional,observed_after_edge l hL sl sL.le]
      exact (stationary_edge_average p hp _ (mul_nonneg hc sL.le) _ (fun x =>
        expected_unit _ (observation_probability p hp clock hc l hL x) _ (fun _ => hTest _))).trans
        (ihl hL left)
    · have right : i ∈ r.labels := (List.mem_append.mp included).resolve_left left
      have conditional (x : Word A) :
          (∑' o, observationLaw p clock (.branch sl l sr r) x o*test (readObservation (.branch sl l sr r) i o)) =
            ∑' o, afterEdge p clock sr r x o*test (readObservation r i o) := by
        simp_rw [observationLaw_branch,branch_read_right sl sr l r i left]
        exact product_expected_snd _ _ (afterEdge_probability p hp clock sl hc sL.le l hL x)
          (afterEdge_probability p hp clock sr hc sR.le r hR x) _ (fun _ => hTest _)
      simp_rw [conditional,observed_after_edge r hR sr sR.le]
      exact (stationary_edge_average p hp _ (mul_nonneg hc sR.le) _ (fun x =>
        expected_unit _ (observation_probability p hp clock hc r hR x) _ (fun _ => hTest _))).trans
        (ihr hR right)

private theorem unit_point {X : Type} [DecidableEq X] (w : X) (x : X) :
    (if x = w then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := by
  split <;> norm_num

private theorem indicator_expectation {X : Type} [DecidableEq X] (p : Law X) (w : X) :
    (∑' x, p x*(if x = w then (1:ℝ) else 0)) = p w := by
  rw [tsum_eq_single w]
  · simp
  · intro x ne
    simp [ne]

private theorem stationary_leaf_marginal {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (ht : t.Valid) (i : Fin k) :
    wordMarginal i (zoneMass t p clock) = stationary p := by
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  let mix := mixture (stationary p) (observationLaw p clock t)
  have actual : zoneMass t p clock = mix ∘ E := by
    funext w
    change _ = ∑' x, stationary p x*observationWeight p clock false t (observationsFromWords w t) x
    simp only [observationWeight_read,zoneMass]
  have read (w : LeafWords A k) : readObservation t i (E w) = w i := by
    change (observationAt i t (observationsFromWords w t)).getD [] = w i
    simp [observationAt_read,ht.2.2.1 i]
  funext v
  let test (x : Word A) : ℝ := if x = v then 1 else 0
  have form : wordMarginal i (zoneMass t p clock) v =
      ∑' w, zoneMass t p clock w*test (w i) := by
    apply tsum_congr
    intro w
    by_cases e : w i = v <;> simp [test,e]
  rw [form,actual]
  have carry := E.tsum_eq (fun o => mix o*test (readObservation t i o))
  change (∑' w : LeafWords A k, mix (E w)*test (readObservation t i (E w))) = _ at carry
  simp_rw [read] at carry
  apply carry.trans
  rw [mixture_expected _ _ (stationary_probability p hp)
    (observation_probability p hp clock hc t ht.2.2.2) _ (fun x => unit_point v _)]
  exact (stationary_observation_expected p hp clock hc t ht.2.2.2 i (ht.2.2.1 i) test
    (unit_point v)).trans (indicator_expectation _ v)

private theorem pushforward_probability {X Y : Type} [DecidableEq Y]
    (f : X → Y) (p : Law X) (hp : IsProbability p) : IsProbability (pushforward f p) := by
  rw [pushforward_mixture_point]
  exact mixture_isProbability _ _ hp (fun x => pointLaw_probability (f x))

private theorem pushforward_comp_local {X Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : Y → Z) (p : Law X) (hp : IsProbability p) :
    pushforward g (pushforward f p) = pushforward (g ∘ f) p := by
  funext z
  let test (a : Z) : ℝ := if a = z then 1 else 0
  have h := pushforward_expectation f p (fun y => test (g y)) hp.2.summable hp.1
    (fun _ => unit_point z _)
  have a (y : Y) : pushforward f p y*test (g y) = if g y = z then pushforward f p y else 0 := by
    by_cases e : g y = z <;> simp [test,e]
  have b (x : X) : p x*test (g (f x)) = if (g ∘ f) x = z then p x else 0 := by
    by_cases e : g (f x) = z <;> simp [test,e]
  have result := h.tsum_eq
  change (∑' y, pushforward f p y*test (g y)) = ∑' x, p x*test (g (f x)) at result
  simp_rw [a,b] at result
  exact result

private theorem pushforward_product_local {X Y U V : Type} [DecidableEq U] [DecidableEq V]
    (f : X → U) (g : Y → V) (p : Law X) (q : Law Y) (hp : IsProbability p) (hq : IsProbability q) :
    pushforward (fun xy : X × Y => (f xy.1,g xy.2)) (productLaw p q) =
      productLaw (pushforward f p) (pushforward g q) := by
  funext uv
  let p' (x : X) : ℝ := if f x = uv.1 then p x else 0
  let q' (y : Y) : ℝ := if g y = uv.2 then q y else 0
  have pn (x : X) : 0 ≤ p' x := by unfold p'; split; exact hp.1 x; exact le_rfl
  have qn (y : Y) : 0 ≤ q' y := by unfold q'; split; exact hq.1 y; exact le_rfl
  have ps : Summable p' := Summable.of_nonneg_of_le pn
    (fun x => by unfold p'; split; exact le_rfl; exact hp.1 x) hp.2.summable
  have qs : Summable q' := Summable.of_nonneg_of_le qn
    (fun x => by unfold q'; split; exact le_rfl; exact hq.1 x) hq.2.summable
  have product := nonneg_product_hasSum p' q' pn qn _ _ ps.hasSum qs.hasSum
  change (∑' xy : X × Y, if (f xy.1,g xy.2) = uv then productLaw p q xy else 0) = _
  have point (xy : X × Y) : (if (f xy.1,g xy.2) = uv then productLaw p q xy else 0) =
      p' xy.1*q' xy.2 := by
    rcases uv with ⟨u,v⟩
    dsimp [p',q',productLaw]
    by_cases e1 : f xy.1 = u <;> by_cases e2 : g xy.2 = v <;> simp [e1,e2]
  rw [show productLaw (pushforward f p) (pushforward g q) uv = (∑' x, p' x)*(∑' y, q' y) from rfl]
  simpa only [point] using product.tsum_eq

private theorem pushforward_equiv_local {X Y Z : Type} [DecidableEq Z]
    (E : X ≃ Y) (f : Y → Z) (p : Law Y) : pushforward (f ∘ E) (p ∘ E) = pushforward f p := by
  funext z
  exact E.tsum_eq (fun y => if f y = z then p y else 0)

private def appendLaw {A : Type} [DecidableEq A] (p q : Law (Word A)) : Law (Word A) :=
  pushforward (fun xy : Word A × Word A => xy.1 ++ xy.2) (productLaw p q)

private theorem raw_leaf_marginal {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) (i : Fin k) :
    wordMarginal i (rawMass t m) = appendLaw (stationary (m.params 0))
      (appendLaw (stationary (m.params 1)) (stationary (m.params 2))) := by
  let E := zonesEquiv (LeafWords A k)
  let p (j : Fin 3) := zoneMass t (m.params j) (m.clock j)
  let q (j : Fin 3) := stationary (m.params j)
  let read (w : LeafWords A k) := w i
  let readPair (xy : LeafWords A k × LeafWords A k) := (read xy.1,read xy.2)
  let readTriple (xy : LeafWords A k × (LeafWords A k × LeafWords A k)) := (read xy.1,readPair xy.2)
  let merge (xy : Word A × Word A) := xy.1 ++ xy.2
  let mergeRest (xy : Word A × (Word A × Word A)) := (xy.1,merge xy.2)
  have valid (j : Fin 3) : IsProbability (p j) :=
    ⟨zoneMass_nonnegative t _ _ ht (hm.1 j) (hm.2 j).le,
      zoneMass_hasSum t _ _ ht (hm.1 j) (hm.2 j).le⟩
  have qs (j : Fin 3) : IsProbability (q j) := stationary_probability _ (hm.1 j)
  have law : segmentedMass t m = productLaw (p 0) (productLaw (p 1) (p 2)) ∘ E := by
    funext z
    change (∏ j, p j (z j)) = p 0 (z 0)*(p 1 (z 1)*p 2 (z 2))
    simp [Fin.prod_univ_three,mul_assoc]
  have normalized : IsProbability (segmentedMass t m) := by
    rw [law]
    exact probability_equiv E _ (product_isProbability _ _ (valid 0)
      (product_isProbability _ _ (valid 1) (valid 2)))
  have triple : pushforward readTriple (productLaw (p 0) (productLaw (p 1) (p 2))) =
      productLaw (q 0) (productLaw (q 1) (q 2)) := by
    change pushforward (fun xy : LeafWords A k × (LeafWords A k × LeafWords A k) => (read xy.1, readPair xy.2)) _ = _
    rw [pushforward_product_local read readPair _ _ (valid 0)
      (product_isProbability _ _ (valid 1) (valid 2))]
    change productLaw (wordMarginal i (p 0))
      (pushforward (fun xy => (read xy.1,read xy.2)) (productLaw (p 1) (p 2))) = _
    rw [pushforward_product_local read read _ _ (valid 1) (valid 2)]
    change productLaw (wordMarginal i (p 0)) (productLaw (wordMarginal i (p 1))
      (wordMarginal i (p 2))) = _
    have projection (j : Fin 3) : wordMarginal i (p j) = q j :=
      stationary_leaf_marginal _ (hm.1 j) _ (hm.2 j).le t ht i
    simp_rw [projection]
  have edit : read ∘ (concatZones (A:=A) (k:=k)) = (merge ∘ mergeRest ∘ readTriple) ∘ E := by
    funext z
    exact List.append_assoc _ _ _
  change pushforward read (pushforward (concatZones (A:=A) (k:=k)) (segmentedMass t m)) = _
  rw [pushforward_comp_local _ _ _ normalized,edit,law,pushforward_equiv_local]
  change pushforward ((merge ∘ mergeRest) ∘ readTriple) (productLaw (p 0) (productLaw (p 1) (p 2))) = _
  rw [← pushforward_comp_local readTriple (merge ∘ mergeRest) _ (product_isProbability _ _ (valid 0)
    (product_isProbability _ _ (valid 1) (valid 2))),triple]
  rw [← pushforward_comp_local mergeRest merge _ (product_isProbability _ _ (qs 0)
    (product_isProbability _ _ (qs 1) (qs 2)))]
  have unpack : pushforward mergeRest (productLaw (q 0) (productLaw (q 1) (q 2))) =
      productLaw (q 0) (appendLaw (q 1) (q 2)) := by
    change pushforward (fun xy : Word A × (Word A × Word A) => (id xy.1,merge xy.2)) _ = _
    rw [pushforward_product_local id merge _ _ (qs 0)
      (product_isProbability _ _ (qs 1) (qs 2))]
    have idlaw : pushforward id (q 0) = q 0 := by
      funext v
      unfold pushforward
      rw [tsum_eq_single v]
      · simp
      · intro w ne
        simp [ne]
    rw [idlaw]
    rfl
  rw [unpack]
  rfl

private theorem pushforward_fiber {X Y : Type} [DecidableEq Y] (f : X → Y) (p : Law X) (y : Y) :
    pushforward f p y = ∑' x : {x : X // f x = y}, p x := by
  change pushforward f p y = ∑' x : f ⁻¹' ({y} : Set Y), p x
  rw [tsum_subtype (f ⁻¹' ({y} : Set Y)) p]
  exact tsum_congr (fun x => by by_cases h : f x = y <;> simp [Set.indicator,h])

private def addLengthLaw (p q : Law ℕ) : Law ℕ :=
  pushforward (fun xy : ℕ × ℕ => xy.1+xy.2) (productLaw p q)

private def radix {A : Type} (p : Parameters A) (g : Law ℕ) (w : Word A) : ℝ :=
  g w.length * letterMass p w

private def concatFiberEquiv {A : Type} (w : Word A) :
    {xy : Word A × Word A // xy.1 ++ xy.2 = w} ≃ {nm : ℕ × ℕ // nm.1+nm.2 = w.length} where
  toFun xy := ⟨(xy.1.1.length,xy.1.2.length), by simpa using congrArg List.length xy.2⟩
  invFun nm := ⟨(w.take nm.1.1,w.drop nm.1.1),List.take_append_drop _ _⟩
  left_inv := by
    intro xy
    apply Subtype.ext
    apply Prod.ext
    · simpa only using (congrArg (List.take xy.1.1.length) xy.2).symm.trans List.take_left
    · simpa only using (congrArg (List.drop xy.1.1.length) xy.2).symm.trans List.drop_left
  right_inv := by
    intro nm
    apply Subtype.ext
    apply Prod.ext
    · have h := nm.2
      change (w.take nm.1.1).length = nm.1.1
      rw [List.length_take]
      omega
    · have h := nm.2
      change (w.drop nm.1.1).length = nm.1.2
      rw [List.length_drop]
      omega

private theorem append_radix {A : Type} [DecidableEq A] (p : Parameters A) (g h : Law ℕ) :
    appendLaw (radix p g) (radix p h) = radix p (addLengthLaw g h) := by
  funext w
  let E := concatFiberEquiv w
  unfold appendLaw radix addLengthLaw
  rw [pushforward_fiber,pushforward_fiber,← tsum_mul_right]
  have reindex := E.tsum_eq (fun nm => productLaw g h nm.1 * letterMass p w)
  rw [← reindex]
  apply tsum_congr
  intro xy
  change g xy.1.1.length*letterMass p xy.1.1 * (h xy.1.2.length*letterMass p xy.1.2) = _
  change _ = g xy.1.1.length*h xy.1.2.length*letterMass p w
  have append : letterMass p w = letterMass p (xy.1.1 ++ xy.1.2) := congrArg (letterMass p) xy.2.symm
  rw [append]
  unfold letterMass
  simp only [List.map_append,List.prod_append]
  ring

private theorem pushforward_hasSum_weight {X Y : Type} [DecidableEq Y] (f : X → Y)
    (p : Law X) (test : Y → ℝ) {a : ℝ} (hs : HasSum (fun x => p x*test (f x)) a) :
    HasSum (fun y => pushforward f p y*test y) a := by
  let E := Equiv.sigmaFiberEquiv f
  have mapped := E.hasSum_iff.mpr hs
  have factor (y : Y) : HasSum
      (fun x : f ⁻¹' ({y} : Set Y) => p x*test (f x)) (pushforward f p y*test y) := by
    have restrict := hs.summable.subtype (p := fun x => f x ∈ ({y} : Set Y))
    have inFiber (x : f ⁻¹' ({y} : Set Y)) : f x = y := x.property
    have h := restrict.hasSum
    change HasSum (fun x : f ⁻¹' ({y} : Set Y) => p x*test (f x))
      (∑' x : f ⁻¹' ({y} : Set Y), p x*test (f x)) at h
    have total : (∑' x : f ⁻¹' ({y} : Set Y), p x*test (f x)) = pushforward f p y*test y := by
      simp_rw [inFiber,tsum_mul_right]
      rw [pushforward_fiber]
      rfl
    exact total ▸ h
  exact mapped.sigma factor

private theorem addLengthLaw_mean (g h : Law ℕ) (hg : IsProbability g) (hh : IsProbability h)
    (a b : ℝ) (ga : HasSum (fun n => g n*(n:ℝ)) a) (hb : HasSum (fun n => h n*(n:ℝ)) b) :
    HasSum (fun n => addLengthLaw g h n*(n:ℝ)) (a+b) := by
  have left := nonneg_product_hasSum (fun n => g n*(n:ℝ)) h
    (fun n => mul_nonneg (hg.1 n) (Nat.cast_nonneg _)) hh.1 a 1 ga hh.2
  have right := nonneg_product_hasSum g (fun n => h n*(n:ℝ)) hg.1
    (fun n => mul_nonneg (hh.1 n) (Nat.cast_nonneg _)) 1 b hg.2 hb
  have together := left.add right
  apply pushforward_hasSum_weight (fun xy : ℕ × ℕ => xy.1+xy.2) (productLaw g h) (fun n => (n:ℝ))
  have eq (xy : ℕ × ℕ) : g xy.1*(xy.1:ℝ)*h xy.2 + g xy.1*(h xy.2*(xy.2:ℝ)) =
      productLaw g h xy*((xy.1+xy.2:ℕ):ℝ) := by
    simp only [productLaw,Nat.cast_add]
    ring
  simpa only [eq,mul_one,one_mul] using together

private def geomLength {A : Type} (p : Parameters A) (n : ℕ) : ℝ := (1-rho p)*(rho p)^n

private theorem geomLength_probability {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    IsProbability (geomLength p) := by
  have range := rho_range p hp
  refine ⟨fun n => mul_nonneg (sub_nonneg.mpr range.2.le) (pow_nonneg range.1.le _), ?_⟩
  have geo := (hasSum_geometric_of_lt_one range.1.le range.2).mul_left (1-rho p)
  change HasSum (fun n : ℕ => (1-rho p)*(rho p)^n) 1
  simpa only [mul_inv_cancel₀ (sub_pos.mpr range.2).ne'] using geo

private theorem geomLength_mean {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    HasSum (fun n => geomLength p n*(n:ℝ)) (rho p/(1-rho p)) := by
  have range := rho_range p hp
  have rlt : ‖rho p‖ < 1 := by
    change |rho p| < 1
    rw [abs_of_nonneg range.1.le]
    exact range.2
  have base := (hasSum_coe_mul_geometric_of_norm_lt_one rlt).mul_left (1-rho p)
  have eq (n : ℕ) : (1-rho p)*((n:ℝ)*(rho p)^n) = geomLength p n*(n:ℝ) := by
    unfold geomLength
    ring
  have den : (1-rho p)*(rho p/(1-rho p)^2) = rho p/(1-rho p) := by
    field_simp [(sub_pos.mpr range.2).ne']
  simpa only [eq,den] using base

private theorem raw_growing_radix {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (ht : t.Valid) (p : Parameters A) (i : Fin k) (n : ℕ)
    (hm : (growingZones p n).Valid) :
    ∃ g : Law ℕ, IsProbability g ∧
      HasSum (fun j => g j*(j:ℝ)) (growingN n+growingCoreMean n+growingN n) ∧
      wordMarginal i (rawMass t (growingZones p n)) = radix p g := by
  let P := setMean p (growingN n)
  let Q := setMean p (growingCoreMean n)
  have pV : P.Valid := hm.1 0
  have qV : Q.Valid := hm.1 1
  let G := geomLength P
  let H := geomLength Q
  have gN : 0 < growingN n := by unfold growingN; positivity
  have gM : 0 < growingCoreMean n := by
    unfold growingCoreMean
    have one : 1 < growingN n := by unfold growingN; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact sq_pos_of_pos (Real.log_pos one)
  have gProb : IsProbability G := geomLength_probability P pV
  have hProb : IsProbability H := geomLength_probability Q qV
  have innerProb : IsProbability (addLengthLaw H G) := pushforward_probability _ _
    (product_isProbability _ _ hProb gProb)
  have gMean := geomLength_mean P pV
  have hMean := geomLength_mean Q qV
  change HasSum _ (rho (setMean p (growingN n))/(1-rho (setMean p (growingN n)))) at gMean
  change HasSum _ (rho (setMean p (growingCoreMean n))/(1-rho (setMean p (growingCoreMean n)))) at hMean
  rw [(setMean_ratio p _ gN).2] at gMean
  rw [(setMean_ratio p _ gM).2] at hMean
  refine ⟨addLengthLaw G (addLengthLaw H G),pushforward_probability _ _
    (product_isProbability _ _ gProb innerProb),?_,?_⟩
  · rw [add_assoc]
    exact addLengthLaw_mean _ _ gProb innerProb _ _ gMean
      (addLengthLaw_mean _ _ hProb gProb _ _ hMean gMean)
  · rw [raw_leaf_marginal t _ ht hm i]
    change appendLaw (radix p G) (appendLaw (radix p H) (radix p G)) = _
    rw [append_radix,append_radix]

private def tupleWeight {A : Type} (p : Parameters A) {n : ℕ} (f : Fin n → A) : ℝ :=
  ∏ i, p.pi (f i)

private theorem tupleWeight_nonnegative {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    {n : ℕ} (f : Fin n → A) : 0 ≤ tupleWeight p f :=
  Finset.prod_nonneg (fun _ _ => hp.2.2.1 _)

private theorem tupleWeight_total {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (n : ℕ) : (∑ f : Fin n → A, tupleWeight p f) = 1 := by
  unfold tupleWeight
  rw [← Fintype.sum_pow,hp.2.2.2.1,one_pow]

private theorem tupleWeight_append {A : Type} (p : Parameters A) {u v : ℕ}
    (x : Fin u → A) (y : Fin v → A) :
    tupleWeight p (Fin.append x y) = tupleWeight p x * tupleWeight p y := by
  simp [tupleWeight,Fin.prod_univ_add]

private def tupleAppendEquiv (A : Type) (u v : ℕ) :
    (Fin u → A) × (Fin v → A) ≃ (Fin (u+v) → A) where
  toFun x := Fin.append x.1 x.2
  invFun z := (fun i => z (Fin.castAdd v i), fun i => z (Fin.natAdd u i))
  left_inv x := by ext i <;> simp
  right_inv _ := Fin.append_castAdd_natAdd

private theorem sum_slice_of_iid_tuple {A : Type} [Fintype A]
    (p : Parameters A) (hp : p.Valid) (u h v : ℕ) (test : Word A → ℝ) :
    (∑ f : Fin (u+(h+v)) → A, tupleWeight p f * test (((List.ofFn f).drop u).take h)) =
      ∑ g : Fin h → A, tupleWeight p g*test (List.ofFn g) := by
  let E := (Equiv.prodCongr (Equiv.refl (Fin u → A)) (tupleAppendEquiv A h v)).trans
    (tupleAppendEquiv A u (h+v))
  let F (f : Fin (u+(h+v)) → A) := tupleWeight p f * test (((List.ofFn f).drop u).take h)
  have hE := E.sum_comp F
  change _ = _ at hE
  rw [← hE]
  have form (x : (Fin u → A) × ((Fin h → A) × (Fin v → A))) :
      F (E x) = tupleWeight p x.1 * (tupleWeight p x.2.1*test (List.ofFn x.2.1)*tupleWeight p x.2.2) := by
    change tupleWeight p (Fin.append x.1 (Fin.append x.2.1 x.2.2)) *
      test (((List.ofFn (Fin.append x.1 (Fin.append x.2.1 x.2.2))).drop u).take h) = _
    have cut : (((List.ofFn (Fin.append x.1 (Fin.append x.2.1 x.2.2))).drop u).take h) = List.ofFn x.2.1 := by
      rw [List.ofFn_fin_append,List.ofFn_fin_append]
      have first : (List.ofFn x.1 ++ (List.ofFn x.2.1 ++ List.ofFn x.2.2)).drop u =
          List.ofFn x.2.1 ++ List.ofFn x.2.2 := by
        simpa only [List.length_ofFn] using (List.drop_left (l₁:=List.ofFn x.1)
          (l₂:=List.ofFn x.2.1 ++ List.ofFn x.2.2))
      rw [first]
      simpa only [List.length_ofFn] using
        (List.take_left (l₁:=List.ofFn x.2.1) (l₂:=List.ofFn x.2.2))
    rw [cut,tupleWeight_append,tupleWeight_append]
    ring
  simp_rw [form]
  rw [Fintype.sum_prod_type]
  have inner (x : Fin u → A) :
      (∑ y : (Fin h → A) × (Fin v → A), tupleWeight p x *
        (tupleWeight p y.1*test (List.ofFn y.1)*tupleWeight p y.2)) =
      tupleWeight p x*(∑ g : Fin h → A, tupleWeight p g*test (List.ofFn g)) := by
    rw [← Finset.mul_sum,Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    change (∑ y : Fin v → A, tupleWeight p g*test (List.ofFn g)*tupleWeight p y) = _
    rw [← Finset.mul_sum,tupleWeight_total p hp v,mul_one]
  simp_rw [inner,← Finset.sum_mul,tupleWeight_total p hp u,one_mul]

private theorem sum_fitted_slice {A : Type} [Fintype A]
    (p : Parameters A) (hp : p.Valid) (n u h : ℕ) (fit : u+h ≤ n) (test : Word A → ℝ) :
    (∑ f : Fin n → A, tupleWeight p f * test (((List.ofFn f).drop u).take h)) =
      ∑ g : Fin h → A, tupleWeight p g*test (List.ofFn g) := by
  obtain ⟨v,hn⟩ := Nat.exists_eq_add_of_le fit
  rw [add_assoc] at hn
  subst n
  exact sum_slice_of_iid_tuple p hp u h v test

private def segment {A : Type} (u h : ℕ) (w : Word A) : Word A := (w.drop u).take h

private theorem iid_fixed_match {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (n m u v h : ℕ) (hf : u+h ≤ n) (hg : v+h ≤ m) :
    (∑ x : Fin n → A, ∑ y : Fin m → A, tupleWeight p x*tupleWeight p y*
      (if segment u h (List.ofFn x) = segment v h (List.ofFn y) then 1 else (0:ℝ))) =
      (collision p)^h := by
  have right (x : Fin n → A) :
      (∑ y : Fin m → A, tupleWeight p x*tupleWeight p y*
        (if segment u h (List.ofFn x) = segment v h (List.ofFn y) then 1 else (0:ℝ))) =
      tupleWeight p x*(∑ y : Fin h → A, tupleWeight p y*
        (if segment u h (List.ofFn x) = List.ofFn y then 1 else (0:ℝ))) := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    congr 1
    exact sum_fitted_slice p hp m v h hg (fun w => if segment u h (List.ofFn x) = w then 1 else 0)
  simp_rw [right]
  unfold segment
  rw [sum_fitted_slice p hp n u h hf (fun z => ∑ y : Fin h → A, tupleWeight p y*
    (if z = List.ofFn y then 1 else (0:ℝ)))]
  have diag (x : Fin h → A) :
      (∑ y : Fin h → A, tupleWeight p y * (if List.ofFn x = List.ofFn y then 1 else (0:ℝ))) =
      tupleWeight p x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ ne
      have unequal : List.ofFn x ≠ List.ofFn y := fun e => ne (List.ofFn_injective e).symm
      simp [unequal]
    · intro absent
      exact (absent (Finset.mem_univ x)).elim
  simp_rw [diag,tupleWeight,← Finset.prod_mul_distrib,← pow_two]
  exact (Fintype.sum_pow (fun a => (p.pi a)^2) h).symm

private def sliceIndicator {A : Type} (u v h : ℕ) (x y : Word A) : ℝ :=
  if u+h ≤ x.length ∧ v+h ≤ y.length ∧ segment u h x = segment v h y then 1 else 0

private theorem sliceIndicator_nonnegative {A : Type} (u v h : ℕ) (x y : Word A) :
    0 ≤ sliceIndicator u v h x y := by
  unfold sliceIndicator
  split <;> norm_num

private theorem matched_implies_indicator_sum {A : Type} (x y : Word A) (h : ℕ) (positive : 0 < h) :
    (if sharedSubstring h (x,y) then 1 else (0:ℝ)) ≤
      ∑ u : Fin x.length, ∑ v : Fin y.length, sliceIndicator u v h x y := by
  by_cases yes : sharedSubstring h (x,y)
  · obtain ⟨u,v,hu,hv,e⟩ := yes
    have hit : sliceIndicator u v h x y = 1 := by simp [sliceIndicator,hu,hv,segment,e]
    have uLt : u < x.length := by change u+h ≤ x.length at hu; omega
    have vLt : v < y.length := by change v+h ≤ y.length at hv; omega
    have H := Finset.single_le_sum (s:=Finset.univ) (f := fun i : Fin y.length => sliceIndicator u i h x y)
      (fun i _ => sliceIndicator_nonnegative u i h x y) (Finset.mem_univ (⟨v,vLt⟩ : Fin y.length))
    have J := Finset.single_le_sum (s:=Finset.univ)
      (f := fun j : Fin x.length => ∑ i : Fin y.length, sliceIndicator j i h x y)
      (fun j _ => Finset.sum_nonneg (fun i _ => sliceIndicator_nonnegative j i h x y))
      (Finset.mem_univ (⟨u,uLt⟩ : Fin x.length))
    simp only [ite_eq_left (show sharedSubstring h (x,y) from ⟨u,v,hu,hv,e⟩)]
    exact hit ▸ H.trans J
  · simp only [ite_eq_right yes]
    exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => sliceIndicator_nonnegative u v h x y))

/-- The union bound on matches in two independent iid words of fixed lengths. -/
private theorem iid_fixed_substring_bound {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (n m h : ℕ) (positive : 0 < h) :
    (∑ x : Fin n → A, ∑ y : Fin m → A, tupleWeight p x*tupleWeight p y*
      (if sharedSubstring h (List.ofFn x,List.ofFn y) then 1 else (0:ℝ))) ≤
      (n:ℝ)*(m:ℝ)*(collision p)^h := by
  have adapted (x y : Word A) (n' m' : ℕ) (xe : x.length = n') (ye : y.length = m') :
      (if sharedSubstring h (x,y) then 1 else (0:ℝ)) ≤
      ∑ u : Fin n', ∑ v : Fin m', sliceIndicator u v h x y := by
    subst n'
    subst m'
    exact matched_implies_indicator_sum x y h positive
  have all (x : Fin n → A) (y : Fin m → A) :
      (if sharedSubstring h (List.ofFn x,List.ofFn y) then 1 else (0:ℝ)) ≤
      ∑ u : Fin n, ∑ v : Fin m, sliceIndicator u v h (List.ofFn x) (List.ofFn y) := by
    exact adapted (List.ofFn x) (List.ofFn y) n m List.length_ofFn List.length_ofFn
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (x : Fin n → A) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun (y : Fin m → A) _ =>
      mul_le_mul_of_nonneg_left (all x y) (mul_nonneg
        (tupleWeight_nonnegative p hp x) (tupleWeight_nonnegative p hp y))))
  apply bound.trans
  simp_rw [Finset.mul_sum]
  let F (x : Fin n → A) (y : Fin m → A) (u : Fin n) (v : Fin m) :=
    tupleWeight p x*tupleWeight p y*sliceIndicator u v h (List.ofFn x) (List.ofFn y)
  change (∑ x, ∑ y, ∑ u, ∑ v, F x y u v) ≤ _
  have commute : (∑ x, ∑ y, ∑ u, ∑ v, F x y u v) =
      ∑ u, ∑ v, ∑ x, ∑ y, F x y u v := by
    calc
      _ = ∑ xy : (Fin n → A) × (Fin m → A), ∑ uv : Fin n × Fin m, F xy.1 xy.2 uv.1 uv.2 := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ uv : Fin n × Fin m, ∑ xy : (Fin n → A) × (Fin m → A), F xy.1 xy.2 uv.1 uv.2 :=
        Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [commute]
  have collisionNN : 0 ≤ collision p := Finset.sum_nonneg (fun a _ => sq_nonneg (p.pi a))
  have justOne (u : Fin n) (v : Fin m) :
      (∑ x : Fin n → A, ∑ y : Fin m → A,
        tupleWeight p x*tupleWeight p y*sliceIndicator u v h (List.ofFn x) (List.ofFn y)) ≤
      (collision p)^h := by
    by_cases H : (u:ℕ)+h ≤ n
    · by_cases J : (v:ℕ)+h ≤ m
      · have hEq (x : Fin n → A) (y : Fin m → A) :
            sliceIndicator u v h (List.ofFn x) (List.ofFn y) =
              if segment u h (List.ofFn x) = segment v h (List.ofFn y) then 1 else 0 := by
          unfold sliceIndicator
          simp only [List.length_ofFn,H,J,true_and]
        simp_rw [hEq]
        exact (iid_fixed_match p hp n m u v h H J).le
      · simpa [sliceIndicator,J] using pow_nonneg collisionNN h
    · simpa [sliceIndicator,H] using pow_nonneg collisionNN h
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun (u : Fin n) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun (v : Fin m) _ => justOne u v))
  change (∑ u, ∑ v, ∑ x, ∑ y, F x y u v) ≤ _
  convert total using 1
  simp [mul_assoc,mul_comm,mul_left_comm]

private def pairOfLengthTuples (A : Type) :
    (Σ lengths : ℕ × ℕ, (Fin lengths.1 → A) × (Fin lengths.2 → A)) ≃
      (Σ n, Fin n → A) × (Σ m, Fin m → A) where
  toFun x := (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
  invFun x := ⟨(x.1.1,x.2.1),(x.1.2,x.2.2)⟩
  left_inv := by rintro ⟨⟨n,m⟩,f,g⟩; rfl
  right_inv := by rintro ⟨⟨n,f⟩,⟨m,g⟩⟩; rfl

private theorem radix_probability {A : Type} [Fintype A]
    (p : Parameters A) (hp : p.Valid) (g : Law ℕ) (hg : IsProbability g) :
    IsProbability (radix p g) :=
  ⟨fun w => mul_nonneg (hg.1 w.length) (letterMass_nonneg p hp _),
    iidLength_hasSum p hp g hg.1 1 hg.2⟩

private theorem radix_substring_bound {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (g f : Law ℕ) (hg : IsProbability g) (hf : IsProbability f)
    (a b : ℝ) (ga : HasSum (fun n => g n*(n:ℝ)) a) (fb : HasSum (fun m => f m*(m:ℝ)) b)
    (h : ℕ) (hP : 0 < h) :
    substringMass h (productWords (radix p g) (radix p f)) ≤ a*b*(collision p)^h := by
  let mass := productLaw (radix p g) (radix p f)
  let test (w : Word A × Word A) := eventScore (sharedSubstring h) w
  let sum : ℝ := substringMass h mass
  have direct : HasSum (fun w => mass w*test w) sum := by
    have hd := bounded_weight_summable mass test (product_isProbability _ _
      (radix_probability p hp g hg) (radix_probability p hp f hf)) (eventScore_unit _)
    have point (w : Word A × Word A) : mass w*test w = if sharedSubstring h w then mass w else 0 := by
      by_cases e : sharedSubstring h w <;> simp [test,eventScore,e]
    have carried := hd.hasSum
    rw [show (∑' w, mass w*test w) = sum from tsum_congr point] at carried
    exact carried
  let E := (pairOfLengthTuples A).trans (Equiv.prodCongr List.equivSigmaTuple.symm List.equivSigmaTuple.symm)
  let cell (l : ℕ × ℕ) (xy : (Fin l.1 → A) × (Fin l.2 → A)) : ℝ :=
    tupleWeight p xy.1 * tupleWeight p xy.2 *
      (if sharedSubstring h (List.ofFn xy.1,List.ofFn xy.2) then 1 else 0)
  let whole (x : Σ l : ℕ × ℕ, (Fin l.1 → A) × (Fin l.2 → A)) :=
    g x.1.1*f x.1.2*cell x.1 x.2
  have letters {n : ℕ} (x : Fin n → A) : letterMass p (List.ofFn x) = tupleWeight p x := by
    simp [letterMass,tupleWeight,List.map_ofFn,List.prod_ofFn]
  have conversion (x : Σ l : ℕ × ℕ, (Fin l.1 → A) × (Fin l.2 → A)) :
      mass (E x)*test (E x) = whole x := by
    change radix p g (List.ofFn x.2.1)*radix p f (List.ofFn x.2.2)*test (List.ofFn x.2.1,List.ofFn x.2.2) = _
    simp only [radix,List.length_ofFn,letters,test,eventScore,whole,cell]
    ring
  have moved := E.hasSum_iff.mpr direct
  change HasSum (fun x => mass (E x)*test (E x)) sum at moved
  simp_rw [conversion] at moved
  have fibers (l : ℕ × ℕ) : HasSum (fun x : (Fin l.1 → A) × (Fin l.2 → A) => whole ⟨l,x⟩)
      (g l.1*f l.2*(∑ x : Fin l.1 → A, ∑ y : Fin l.2 → A, cell l (x,y))) := by
    convert hasSum_fintype (fun x : (Fin l.1 → A) × (Fin l.2 → A) => whole ⟨l,x⟩) using 1
    simp only [whole,Fintype.sum_prod_type,Finset.mul_sum]
  have totals := moved.sigma fibers
  have lengthProduct := nonneg_product_hasSum (fun n => g n*(n:ℝ)) (fun m => f m*(m:ℝ))
    (fun n => mul_nonneg (hg.1 n) (Nat.cast_nonneg _))
    (fun m => mul_nonneg (hf.1 m) (Nat.cast_nonneg _)) a b ga fb
  have finiteBound := lengthProduct.mul_right ((collision p)^h)
  change sum ≤ a*b*(collision p)^h
  rw [← totals.tsum_eq,← finiteBound.tsum_eq]
  apply totals.summable.tsum_mono finiteBound.summable
  intro l
  have this := iid_fixed_substring_bound p hp l.1 l.2 h hP
  change (∑ x : Fin l.1 → A, ∑ y : Fin l.2 → A, cell l (x,y)) ≤ _ at this
  have H := mul_le_mul_of_nonneg_left this (mul_nonneg (hg.1 l.1) (hf.1 l.2))
  convert H using 1; ring

private theorem threshold_positive_and_weight {A : Type} [Fintype A]
    (p : Parameters A) (hc : collision p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    0 < threshold p n ∧ (collision p)^(threshold p n) ≤ ((growingN n)⁻¹)^3 := by
  let ell := -Real.log (collision p)
  have eP : 0 < ell := neg_pos.mpr (Real.log_neg hc.1 hc.2)
  have aP : 0 < 3*Real.log (growingN n)/ell := div_pos (mul_pos (by norm_num) (growingLog_pos n)) eP
  constructor
  · exact Nat.ceil_pos.mpr aP
  · have upper : 3*Real.log (growingN n)/ell ≤ (threshold p n:ℝ) := Nat.le_ceil _
    have H := (div_le_iff₀ eP).mp upper
    have bound : (threshold p n:ℝ)*Real.log (collision p) ≤ -3*Real.log (growingN n) := by
      dsimp [ell] at H
      linarith
    calc
      _ = Real.exp ((threshold p n:ℝ)*Real.log (collision p)) := by rw [Real.exp_natCast_mul,Real.exp_log hc.1]
      _ ≤ Real.exp (-3*Real.log (growingN n)) := Real.exp_le_exp.mpr bound
      _ = _ := by
        rw [show -3*Real.log (growingN n) = (3:ℕ)*(-Real.log (growingN n)) by ring,
          Real.exp_natCast_mul,Real.exp_neg,Real.exp_log (growingN_pos n)]

theorem growing_null_substring_limit
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (i j : Fin k) (ht : t.Valid) (hp : p.Valid)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    Filter.Tendsto (fun n : ℕ =>
      let pm := rawMass t (growingZones p n)
      substringMass (threshold p n) (productWords (wordMarginal i pm) (wordMarginal j pm)))
      Filter.atTop (nhds 0) := by
  let obs (n : ℕ) := substringMass (threshold p n)
    (productWords (wordMarginal i (rawMass t (growingZones p n)))
      (wordMarginal j (rawMass t (growingZones p n))))
  let mean (n : ℕ) := growingN n+growingCoreMean n+growingN n
  let rate (n : ℕ) := ((2:ℝ)+(growingCoreMean n)/(growingN n))^2*(growingN n)⁻¹
  have nTop : Tendsto growingN atTop atTop := tendsto_atTop_add_const_right atTop (3:ℝ)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ratio0 : Tendsto (fun x : ℝ => (Real.log x)^2/x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have rate0 : Tendsto rate atTop (nhds 0) := by
    have scaled := ((ratio0.comp nTop).const_add (2:ℝ)).pow 2
    simpa [rate,Function.comp_def,growingCoreMean] using scaled.mul (tendsto_inv_atTop_zero.comp nTop)
  have c := collision_range p hp hletters
  have both (n : ℕ) : 0 ≤ obs n ∧ obs n ≤ rate n := by
    have hm := growingZones_valid p hp n
    obtain ⟨g,hg,gi,eg⟩ := raw_growing_radix t ht p i n hm
    obtain ⟨f,hf,fj,ef⟩ := raw_growing_radix t ht p j n hm
    have switch : obs n = substringMass (threshold p n) (productWords (radix p g) (radix p f)) := by
      simp only [obs,eg,ef]
    rw [switch]
    refine ⟨tsum_nonneg (fun x => by
      split
      · exact mul_nonneg ((radix_probability p hp g hg).1 _) ((radix_probability p hp f hf).1 _)
      · exact le_rfl),?_⟩
    have th := threshold_positive_and_weight p c n
    have H := radix_substring_bound p hp g f hg hf _ _ gi fj _ th.1
    refine H.trans ?_
    change mean n*mean n*collision p ^ threshold p n ≤ _
    calc
      _ ≤ mean n*mean n*(growingN n)⁻¹^3 :=
        mul_le_mul_of_nonneg_left th.2 (mul_self_nonneg _)
      _ = rate n := by
        unfold rate mean
        field_simp [(growingN_pos n).ne']
        ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate0
    (fun n => (both n).1) (fun n => (both n).2)

end FastFlank
