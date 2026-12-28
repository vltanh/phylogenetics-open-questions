module

public import BoundaryTrees.Rates

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section

variable {m : Model} {a b r : Spectrum} {d : Character}

lemma right_bound (u : positiveNormalized r) (f : splitPair m false r a b) (h : Character) :
    b h ≤ min 1 (r h)⁻¹ := by
  have e := f.1.2.1 h
  rw [f.2.2] at e
  exact le_min (f.2.1.2.1 h) (by rw [← one_div, le_div_iff₀ (u.2 h),mul_comm];exact e)

lemma one_bound {x : ℝ} (u : 0 < x) : x * min 1 x⁻¹ ≤ 1 :=
  (cap_inv_mul u).symm.le.trans (min_le_left ..)

lemma greatest_right {u v : Spectrum} (p : positiveNormalized r)
    (f : splitPair m false r u v) (l : ∀ a b, splitPair m false r a b → ∀ h, b h ≤ v h) :
    greatestPair m false r u v := by
  refine ⟨f,fun a b g h => ⟨?_,l a b g h⟩⟩
  rw [f.2.2,g.2.2]
  exact mul_le_mul_of_nonneg_left (l a b g h) (p.2 h).le

lemma jc_stoch (p : positiveNormalized a) (w : modelEqualities .JC a) (l : unitBounded a) :
    allowed .JC false a := by
  refine ⟨p,l,w,fun h j k i v _ _ _ _ => ⟨?_,by simp⟩⟩
  rw [w j h v i, add_comm]
  linarith [l k]

/-- `prop:jcpeak` The stochastic JC boundary has a greatest compatible pair. -/
theorem Proof.jc_peak (r : Spectrum) (p : positiveNormalized r) (e : modelEqualities .JC r) :
    greatestPair .JC false r (cap r) (cap (inverse r)) := by
  apply greatest_right p
  · have h {s : Spectrum} (u : positiveNormalized s) (f : modelEqualities .JC s) :
        allowed .JC false (cap s) :=
      jc_stoch (cap_pos u) (shape_of_eq f fun _ _ _ _ a => congrArg (min 1) a)
        (fun _ => min_le_left ..)
    exact ⟨h p e,h (inv_pos_norm p) (inv_equal e),fun d => cap_inv_mul (p.2 d)⟩
  exact fun _ _ g => right_bound p g

lemma k2p_val (e : modelEqualities .K2P a) (i : d ≠ 0) (j : d ≠ (0,1)) :
    a d = a (1,0) := by
  have f : ∀ x : Character, x ≠ 0 → x ≠ (0,1) → upperKimura x := by
    unfold upperKimura
    decide
  exact e d _ (f d i j) (.inl rfl)

lemma k2p_ineq (e : allowed .K2P false a) : 2 * a (1,0) ≤ 1 + a (0,1) := by
  have f := (e.2.2.2 (0,1) (1,0) (1,1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  rwa [k2p_val e.2.2.1 (d := (1,1)) (by decide) (by decide),← two_mul] at f

lemma k2p_stoch (p : positiveNormalized a) (w : modelEqualities .K2P a)
    (u : a (0,1) ≤ 1) (e : 2 * a (1,0) ≤ 1 + a (0,1)) : allowed .K2P false a := by
  refine ⟨p,fun h => ?_,w,fun h j k i v f x y z => ⟨?_,by simp⟩⟩
  · by_cases i : h = 0
    · exact (i ▸ p.1 : a h = 1).le
    by_cases j : h = (0,1)
    · exact j.symm ▸ u
    rw [k2p_val w i j]
    linarith
  · by_cases l : h = (0,1)
    · rw [k2p_val w v (fun eq => x (l.trans eq.symm)),
          k2p_val w f (fun eq => y (l.trans eq.symm)),l,← two_mul]
      exact e
    rw [k2p_val w i l]
    by_cases n : j = (0,1)
    · rw [k2p_val w f (fun eq => z (n.trans eq.symm)),n]
      linarith
    rw [k2p_val w v n]
    by_cases b : k = (0,1)
    · rw [b]
      linarith
    rw [k2p_val w f b]
    linarith

/-- `prop:k2peak` The stochastic K2P boundary has a greatest compatible pair. -/
theorem Proof.k2_peak (r : Spectrum) (p : positiveNormalized r) (e : modelEqualities .K2P r) :
    greatestPair .K2P false r (r * kimuraTop r) (kimuraTop r) := by
  have i := p.2 (0,1)
  have j := p.2 (1,0)
  let y := min 1 (r (0,1))⁻¹
  have yp : 0 < y := lt_min zero_lt_one (inv_pos.mpr i)
  have o : ((1,0) : Character) ≠ 0 := by decide
  have f : ((0,1) : Character) ≠ 0 := by decide
  have g : ((1,0) : Character) ≠ (0,1) := by decide
  have yo : kimuraTop r (0,1) = y := by simp [kimuraTop,y,f]
  have xo : kimuraTop r (1,0) = min ((1+y)/2) ((1+r (0,1)*y)/(2*r (1,0))) := by
    simp only [kimuraTop,y,ite_eq_right o,ite_eq_right g]
  have u : positiveNormalized (kimuraTop r) := by
    refine ⟨by simp [kimuraTop],fun h => ?_⟩
    unfold kimuraTop
    split_ifs <;> positivity
  have w : modelEqualities .K2P (kimuraTop r) := by
    intro h k a b
    have eq (d : Character) (hd : upperKimura d) : kimuraTop r d = kimuraTop r (1,0) := by
      have ne : d ≠ (0,1) := by rcases hd with rfl|rfl <;> decide
      simp only [kimuraTop,ite_eq_right (upper_ne hd),ite_eq_right ne,ite_eq_right o,ite_eq_right g]
    exact (eq h a).trans (eq k b).symm
  apply greatest_right p
  · refine ⟨k2p_stoch (norm_mul p u) (shape_mul e w) ?_ ?_,k2p_stoch u w ?_ ?_,fun _ => rfl⟩
    · rw [Pi.mul_apply,yo]
      exact one_bound i
    · rw [Pi.mul_apply,Pi.mul_apply,yo,xo,← mul_assoc,mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 2*r (1,0))).mp (min_le_right ..)
    · rw [yo]
      exact min_le_left ..
    rw [xo,yo,mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (min_le_left ..)
  intro a b v h
  by_cases z : h = 0
  · rw [z,v.2.1.1.1,u.1]
  have l : b (0,1) ≤ y := right_bound p v _
  by_cases n : h = (0,1)
  · rwa [n,yo]
  rw [k2p_val v.2.1.2.2.1 z n,k2p_val w z n,xo]
  have k := k2p_ineq v.1
  rw [v.2.2,v.2.2] at k
  refine le_min (by linarith [k2p_ineq v.2.1]) ?_
  rw [le_div_iff₀ (by positivity : 0 < 2*r (1,0))]
  linarith [mul_le_mul_of_nonneg_left l i.le]

def liftOne (a : Spectrum) (d : Character) (t : ℝ) : Spectrum :=
  fun h => if h = 0 then 1 else (a h + if h = d then t else 0)/2

lemma lift_stoch (u : allowed .K3P false a) {t : ℝ} (p : 0 < t) (l : t ≤ 1) :
    allowed .K3P false (liftOne a d t) := by
  refine ⟨⟨by simp [liftOne],fun h => ?_⟩,fun h => ?_,trivial,
    fun h j k i v w x y z => ⟨?_,by simp⟩⟩
  · have := u.1.2 h
    unfold liftOne
    split_ifs <;> positivity
  · unfold liftOne
    split_ifs <;> linarith [u.2.1 h]
  have f := (u.2.2.2 h j k i v w x y z).1
  simp only [liftOne,ite_eq_right i,ite_eq_right v,ite_eq_right w]
  have g : (if j = d then t else 0) + (if k = d then t else 0) ≤ 1 := by
    by_cases b : j = d
    · rw [ite_eq_left b,ite_eq_right (fun e => z (b.trans e.symm)),add_zero]
      exact l
    rw [ite_eq_right b,zero_add]
    split <;> linarith
  split_ifs at g ⊢ <;> linarith

lemma k3_union (p : positiveNormalized r) (e : greatestPair .K3P false r a b) (h : Character) :
    a h = 1 ∨ b h = 1 := by
  by_cases f : h = 0
  · exact .inl (f ▸ e.1.1.1.1)
  let t := min 1 (r h)⁻¹
  have m : 0 < t := lt_min zero_lt_one (inv_pos.mpr (p.2 h))
  have v : splitPair .K3P false r (liftOne a h (r h * t)) (liftOne b h t) := by
    refine ⟨lift_stoch e.1.1 (mul_pos (p.2 h) m) (one_bound (p.2 h)),
      lift_stoch e.1.2.1 m (min_le_left ..),fun j => ?_⟩
    by_cases n : j = 0
    · simp [n,liftOne,p.1]
    simp only [liftOne,ite_eq_right n,e.1.2.2 j]
    split
    · subst j
      ring
    ring
  have l := (e.2 _ _ v h).2
  simp only [liftOne,ite_eq_right f,ite_true] at l
  have s : b h = t := le_antisymm (right_bound p e.1 h) (by linarith)
  rw [e.1.2.2 h,s]
  rcases le_total 1 (r h)⁻¹ with z|z
  · exact .inr (min_eq_left z)
  exact .inl (by rw [show t = (r h)⁻¹ from min_eq_right z,mul_inv_cancel₀ (p.2 h).ne'])

lemma two_unit (u : allowed .K3P false a) {h j : Character} (i : h ≠ 0) (v : j ≠ 0)
    (x : h ≠ j) (y : a h = 1) (z : a j = 1) : a = identity := by
  funext k
  change a k = 1
  by_cases w : k = 0
  · exact w ▸ u.1.1
  by_cases l : k = h
  · rwa [l]
  by_cases g : k = j
  · rwa [g]
  linarith [(u.2.2.2 k h j w i v l g x).1,u.2.1 k]

/-- `thm:k3peak` The stochastic K3P boundary has a greatest compatible pair exactly
when the ratio or its reciprocal is admissible. -/
theorem Proof.k3_peak (r : Spectrum) (p : positiveNormalized r) :
    (∃ a b, greatestPair .K3P false r a b) ↔
      allowed .K3P false r ∨ allowed .K3P false (inverse r) := by
  constructor
  · rintro ⟨a,b,f⟩
    have g : a = identity ∨ b = identity := by
      obtain ⟨j,k,v,w,x,y,z⟩ := nz_chars (1,0) (by decide)
      have i : ((1,0) : Character) ≠ 0 := by decide
      rcases k3_union p f (1,0) with h|h
      · rcases k3_union p f j with s|s
        · exact .inl (two_unit f.1.1 i v x h s)
        rcases k3_union p f k with t|t
        · exact .inl (two_unit f.1.1 i w y h t)
        exact .inr (two_unit f.1.2.1 v w z s t)
      rcases k3_union p f j with s|s
      · rcases k3_union p f k with t|t
        · exact .inl (two_unit f.1.1 v w z s t)
        exact .inr (two_unit f.1.2.1 i w y h t)
      exact .inr (two_unit f.1.2.1 i v x h s)
    rcases g with g|g
    · have l : b = inverse r := by
        funext h
        have t := f.1.2.2 h
        rw [g,identity] at t
        rw [inverse,← one_div,eq_div_iff (p.2 h).ne',mul_comm]
        exact t.symm
      exact .inr (l ▸ f.1.2.1)
    have l : a = r := by
      funext h
      rw [f.1.2.2,g,identity,mul_one]
    exact .inl (l ▸ f.1.1)
  rintro (e|e)
  · exact ⟨r,identity,greatest_right p ⟨e,allowed_id ..,fun _ => (mul_one _).symm⟩
      (fun _ _ f => f.2.1.2.1)⟩
  exact ⟨identity,inverse r,greatest_right p
    ⟨allowed_id ..,e,fun h => (mul_inv_cancel₀ (p.2 h).ne').symm⟩
    (fun _ _ f h => (right_bound p f h).trans (min_le_right ..))⟩

end
end BoundaryTrees
