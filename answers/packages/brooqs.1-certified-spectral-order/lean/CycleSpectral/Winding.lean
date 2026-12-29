module

public import CycleSpectral.Angles

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Real Complex Phylogenetics

private def turn (z w : ℂ) := Complex.arg (-(w/z)) + Real.pi

private lemma turn_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    turn z w = (Complex.arg w - Complex.arg z) +
      2 * Real.pi * (if Complex.arg w ≤ Complex.arg z then (1 : ℝ) else 0) := by
  let t := Complex.arg w - Complex.arg z
  let r := 2 * Real.pi * (if Complex.arg w ≤ Complex.arg z then (1 : ℝ) else 0)
  have he : (Complex.arg (-(w/z)) : Real.Angle) = ↑(t + r - Real.pi) := by
    have he : (r : Real.Angle) = 0 := by
      unfold r
      split_ifs <;> simp [Real.Angle.coe_two_pi]
    rw [Complex.arg_neg_coe_angle (div_ne_zero hw hz),Complex.arg_div_coe_angle hw hz,
      Real.Angle.coe_sub,Real.Angle.coe_add,he,add_zero]
    unfold t
    rw [Real.Angle.coe_sub,Real.Angle.sub_coe_pi_eq_add_coe_pi]
  have h₁ := Complex.neg_pi_lt_arg z
  have h₂ := Complex.arg_le_pi z
  have h₃ := Complex.neg_pi_lt_arg w
  have h₄ := Complex.arg_le_pi w
  have hl : -Real.pi < t + r - Real.pi ∧ t + r - Real.pi ≤ Real.pi := by
    unfold t r
    split_ifs <;> constructor <;> linarith
  have he' := congrArg Real.Angle.toReal he
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr hl,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩] at he'
  exact (eq_sub_iff_add_eq.mp he')

private lemma turn_cont {f g : ℝ → ℂ} {I : Set ℝ} (hf : ContinuousOn f I)
    (hg : ContinuousOn g I)
    (hn : ∀ t ∈ I, f t ≠ 0) (h : ∀ t ∈ I, -(g t / f t) ∈ Complex.slitPlane) :
    ContinuousOn (fun t => turn (f t) (g t)) I := by
  apply ContinuousOn.add _ continuousOn_const
  exact Complex.continuousOn_arg.comp (hg.div hf hn).neg h

variable {d : ℕ} [NeZero d]

private def downs (z : Fin d → ℂ) :=
  univ.filter fun i => Complex.arg (z (i+1)) ≤ Complex.arg (z i)

private lemma turns (z : Fin d → ℂ) (hn : ∀ i, z i ≠ 0) :
    (∑ i, turn (z i) (z (i+1))) = 2 * Real.pi * ((downs z).card : ℝ) := by
  have h : (∑ i, Complex.arg (z (i+1))) = ∑ i, Complex.arg (z i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin d)) (fun i => Complex.arg (z i))
  simp only [turn_eq (hn _) (hn _),sum_add_distrib,sum_sub_distrib,h,sub_self,zero_add,
    ← mul_sum,sum_boole,downs]

private lemma descent_eq {z : ℝ → Fin d → ℂ}
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, z t i ≠ 0)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      -(z t (i+1) / z t i) ∈ Complex.slitPlane) :
    (downs (z 0)).card = (downs (z 1)).card := by
  let w := fun t => ∑ i, turn (z t i) (z t (i+1))
  have hc : ContinuousOn w (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => turn_cont (hz i) (hz (i+1)) (fun t ht => hn t ht i) (fun t ht => he t ht i)
  have h t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      w t = 2 * Real.pi * ((downs (z t)).card : ℝ) :=
    turns _ (hn t ht)
  have hs : w '' Set.Icc 0 1 ⊆ Set.range (fun k : ℕ => 2 * Real.pi * k) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,(h _ ht).symm⟩
  have heq : w 0 = w 1 := (Set.countable_range _).isTotallyDisconnected _ hs
    (isPreconnected_Icc.image _ hc) ⟨0,by simp,rfl⟩ ⟨1,by simp,rfl⟩
  rw [h 0 (by simp),h 1 (by simp)] at heq
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) heq)

private lemma descent_one {n : ℕ} (z : Fin (n+1) → ℂ)
    (h : StrictMono fun i => Complex.arg (z i)) :
    (downs z).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨Fin.last n,?_⟩
  ext i
  simp only [downs,mem_filter,mem_univ,true_and,mem_singleton]
  induction i using Fin.lastCases with
  | last => simpa using (h.monotone (Fin.zero_le (Fin.last n)))
  | cast i =>
    rw [Fin.coeSucc_eq_succ]
    exact iff_of_false (h i.castSucc_lt_succ).not_ge (Fin.castSucc_lt_last i).ne

private lemma rotated_strict {n : ℕ} {z : Fin (n+1) → ℂ} (h : (downs z).card = 1) :
    ∃ r, StrictMono fun i => Complex.arg (z (i+r)) := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  refine ⟨a+1,Fin.strictMono_iff_lt_succ.mpr fun i => ?_⟩
  have hc : i.castSucc + (a+1) ≠ a := by
    rw [add_left_comm, Fin.coeSucc_eq_succ]
    exact fun he => Fin.succ_ne_zero i (add_left_cancel (he.trans (add_zero a).symm))
  have hm : i.castSucc + (a+1) ∉ downs z := by simpa [ha]
  rw [downs,mem_filter] at hm
  have hl := lt_of_not_ge (fun hh => hm ⟨mem_univ _,hh⟩)
  rwa [add_right_comm,Fin.coeSucc_eq_succ] at hl

lemma angular_path {ord : Equiv.Perm (Fin d)}
    (f : ℝ → Fin d → ℝ × ℝ)
    (hc : ∀ i, Continuous fun t => f t i)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, wedge (f t (ord i)) (f t (ord (i+1))) ≠ 0)
    (ho : AngularOrder (f 0) ord) : AngularOrder (f 1) ord := by
  obtain ⟨_,τ,ht,hτ⟩ := angular_iff.mp ho
  let z := fun t i => complexPoint (f t (τ i))
  have hzc (i) : ContinuousOn (fun t => z t i) (Set.Icc 0 1) := by
    unfold z complexPoint
    have := hc (τ i)
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hze : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, wedge (f t (τ i)) (f t (τ (i+1))) ≠ 0 := by
    intro t h i
    obtain ⟨r,hr|hr⟩ := ht
    · rw [hr,hr,add_right_comm]; exact he t h _
    rw [hr,hr]
    intro hh
    apply he t h (r - (i+1))
    rw [show r - (i+1) + 1 = r - i by abel]
    unfold wedge at *
    linarith
  have hn (i) : f 1 i ≠ (0,0) := by
    obtain ⟨j,rfl⟩ := ord.surjective i
    intro hi
    exact he 1 (by simp) j (by simp [wedge,hi])
  have hnz (t) (ht : t ∈ Set.Icc (0:ℝ) 1) i : z t i ≠ 0 := by
    rw [show z t i = complexPoint _ from rfl,complexPoint_ne]
    intro h
    exact hze t ht i (by simp [wedge,h])
  have h := descent_eq (z := z) hzc hnz (by
    intro t ht i
    right
    rw [Complex.neg_im,Complex.div_im,← sub_div]
    have hx : (z t i).re * (z t (i+1)).im - (z t i).im * (z t (i+1)).re ≠ 0 := hze t ht i
    exact neg_ne_zero.mpr (div_ne_zero
      (by simpa only [mul_comm] using hx) (Complex.normSq_pos.mpr (hnz t ht i)).ne'))
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    rw [descent_one _ hτ] at h
    obtain ⟨r,hr⟩ := rotated_strict h.symm
    exact angular_iff.mpr ⟨hn, (Equiv.addRight r).trans τ,
      SameCyclicOrder.trans (show SameCyclicOrder _ τ from ⟨r,Or.inl (fun _ => rfl)⟩) ht,hr⟩

open scoped ComplexConjugate

private lemma turn_conj {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    turn (conj w) (conj z) = turn z w := by
  have hz' : conj z ≠ 0 := by simpa
  have hw' : conj w ≠ 0 := by simpa
  have he : (Complex.arg (-(conj z / conj w)) : Real.Angle) =
      (Complex.arg (-(w/z)) : Real.Angle) := by
    rw [Complex.arg_neg_coe_angle (div_ne_zero hz' hw'),Complex.arg_div_coe_angle hz' hw',
      Complex.arg_neg_coe_angle (div_ne_zero hw hz), Complex.arg_div_coe_angle hw hz,
      Complex.arg_conj_coe_angle,Complex.arg_conj_coe_angle]
    abel
  have ht := congrArg Real.Angle.toReal he
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩] at ht
  rw [turn,turn,ht]

private lemma reorder {z : Fin d → ℂ} {p : Fin d → ℝ × ℝ}
    {τ ord : Equiv.Perm (Fin d)} (ht : SameCyclicOrder τ ord)
    (he : ∀ i, z i = complexPoint (p (τ i)))
    (hn : ∀ i, z i ≠ 0) (h : (downs z).card = 1) : AngularOrder p ord := by
  have hp : ∀ i, p i ≠ (0,0) := by
    intro i
    obtain ⟨j,rfl⟩ := τ.surjective i
    exact complexPoint_ne.mp (he j ▸ hn j)
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    obtain ⟨r,hr⟩ := rotated_strict h
    refine angular_iff.mpr ⟨hp, (Equiv.addRight r).trans τ,
      SameCyclicOrder.trans (show SameCyclicOrder _ τ from ⟨r,Or.inl (fun _ => rfl)⟩) ht,?_⟩
    simpa only [he, Equiv.trans_apply,Equiv.coe_addRight] using hr

private lemma descent_of_strict {z : Fin d → ℂ} (h : StrictMono fun i => Complex.arg (z i)) :
    (downs z).card = 1 := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => exact descent_one _ h

lemma angular_conj {p : Fin d → ℝ × ℝ} {ord : Equiv.Perm (Fin d)} (h : AngularOrder p ord) :
    AngularOrder (fun i => ((p i).1,-(p i).2)) ord := by
  obtain ⟨hp,τ,ht,hτ⟩ := angular_iff.mp h
  let z i := complexPoint (p (τ i))
  have hn (i) : z i ≠ 0 := complexPoint_ne.mpr (hp _)
  let z' := fun i : Fin d => conj (z (-i))
  have hn' (i) : z' i ≠ 0 := by simp [z',hn]
  let γ : Equiv.Perm (Fin d) := (Equiv.neg (Fin d)).trans τ
  have hγ : SameCyclicOrder γ τ := ⟨0,Or.inr fun i => by simp [γ]⟩
  apply reorder (p := fun i => ((p i).1,-(p i).2)) (z := z') (hγ.trans ht) (fun i => rfl) hn'
  have hs : (∑ i, turn (z' i) (z' (i+1))) = ∑ i, turn (z i) (z (i+1)) := by
    let e := (Equiv.addRight (1 : Fin d)).trans (Equiv.neg _)
    apply Eq.trans _ (Equiv.sum_comp e (fun i => turn (z i) (z (i+1))))
    refine sum_congr rfl fun i _ => ?_
    change turn (conj (z (-i))) (conj (z (-(i+1)))) = turn (z (-(i+1))) (z (-(i+1)+1))
    rw [turn_conj (hn _) (hn _),show -(i+1)+1 = -i by abel]
  rw [turns _ hn',turns _ hn,descent_of_strict hτ] at hs
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hs)

def transform (a b c e : ℝ) (x : ℝ × ℝ) := (a*x.1+b*x.2,c*x.1+e*x.2)

private lemma point_sep {x y : ℝ × ℝ} {a b c e : ℝ} (hd : 0 < a*e-b*c)
    (hx : x ≠ (0,0)) (hy : y ≠ (0,0))
    (h : Complex.arg (complexPoint x) ≠ Complex.arg (complexPoint y)) :
    -(complexPoint (transform a b c e y) / complexPoint (transform a b c e x))
      ∈ Complex.slitPlane := by
  let T := fun v => complexPoint (transform a b c e v)
  have inj (u v) (r : ℝ) (ht : T u = (r:ℂ) * T v) :
      complexPoint u = (r:ℂ) * complexPoint v := by
    simp only [T,complexPoint,transform,Complex.ext_iff,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at ht ⊢
    constructor
    · apply mul_left_cancel₀ hd.ne'
      linear_combination e * ht.1 - b * ht.2
    apply mul_left_cancel₀ hd.ne'
    linear_combination a * ht.2 - c * ht.1
  have hn (u) (hu : u ≠ (0,0)) : T u ≠ 0 := by
    intro hh
    exact complexPoint_ne.mpr hu (by simpa using inj u u 0 (by simp [hh]))
  let w := T y / T x
  change 0 < (-w).re ∨ (-w).im ≠ 0
  rw [Complex.neg_re,Complex.neg_im]
  by_contra! hf
  have hr : (w.re:ℂ) = w := by apply Complex.ext <;> simp [neg_eq_zero.mp hf.2]
  have hp : 0 < w.re := lt_of_le_of_ne (by linarith [hf.1]) (by
    intro hh
    have he : w ≠ 0 := div_ne_zero (hn _ hy) (hn _ hx)
    exact he (by rw [← hr,← hh]; simp))
  exact h (by rw [inj y x w.re (by rw [hr];exact (div_mul_cancel₀ _ (hn _ hx)).symm),
    Complex.arg_ofReal_mul hp])

private lemma angular_lift {p : Fin d → ℝ × ℝ} {ord : Equiv.Perm (Fin d)}
    (hd : 4 ≤ d) (h : AngularOrder p ord) (a b c e : ℝ) (ht : 0 ≤ a + e)
    (hD : 0 < a*e - b*c) : AngularOrder (transform a b c e ∘ p) ord := by
  obtain ⟨hp,τ,hτ,hs⟩ := angular_iff.mp h
  let z (t : ℝ) (i) := complexPoint (transform (1-t+t*a) (t*b) (t*c) (1-t+t*e) (p (τ i)))
  have hz (i) : ContinuousOn (fun t => z t i) (Set.Icc 0 1) := by
    simp only [z,complexPoint,transform,Complex.mk_eq_add_mul_I]
    fun_prop
  have hdet (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      0 < (1-t+t*a)*(1-t+t*e) - (t*b)*(t*c) := by
    have hm := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.2) h.1) ht
    rcases h.1.eq_or_lt with h|h
    · subst t; norm_num
    nlinarith [mul_pos (sq_pos_of_pos h) hD,sq_nonneg (1-t)]
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) i :
      -(z t (i+1)/z t i) ∈ Complex.slitPlane := by
    apply point_sep (hdet t h) (hp _) (hp _)
    apply hs.injective.ne
    intro hi
    have h1 : (1:Fin d).val = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0:Fin d) = 1 := add_left_cancel ((add_zero i).trans hi)
    simp [← h0] at h1
  have hn (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) i : z t i ≠ 0 := by
    intro h0
    have e := he t h i
    simp [h0] at e
  have h₀ : z 0 = fun i => complexPoint (p (τ i)) := by ext i; simp [z,transform]
  have h₁ (i) : z 1 i = complexPoint ((transform a b c e ∘ p) (τ i)) := by simp [z,transform]
  exact reorder (z := z 1) hτ h₁ (hn 1 (by simp))
    ((descent_eq hz hn he).symm.trans (by rw [h₀];exact descent_of_strict hs))

lemma angular_transform {p : Fin d → ℝ × ℝ} {ord : Equiv.Perm (Fin d)}
    (hd : 4 ≤ d) (h : AngularOrder p ord) (a b c e : ℝ) (hD : a*e - b*c ≠ 0) :
    AngularOrder (transform a b c e ∘ p) ord := by
  have lift {a b c e : ℝ} (hD : 0 < a*e - b*c) : AngularOrder (transform a b c e ∘ p) ord := by
    rcases le_total 0 (a+e) with ht|ht
    · exact angular_lift hd h _ _ _ _ ht hD
    have h₁ := angular_lift hd h (-a) (-b) (-c) (-e) (by linarith) (by linarith)
    have h₂ := angular_lift hd h₁ 0 (-1) 1 0 (by norm_num) (by norm_num)
    have h₃ := angular_lift hd h₂ 0 (-1) 1 0 (by norm_num) (by norm_num)
    simpa [Function.comp_def,transform,neg_add,add_comm] using h₃
  rcases lt_or_gt_of_ne hD with hd|hd
  · have h₁ := angular_conj (lift (a := a) (b := b) (c := -c) (e := -e) (by linarith))
    simpa [Function.comp_def,transform,neg_add,add_comm] using h₁
  exact lift hd

end CycleSpectral
