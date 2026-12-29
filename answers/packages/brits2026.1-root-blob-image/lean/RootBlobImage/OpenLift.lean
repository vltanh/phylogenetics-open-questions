module

public import RootBlobImage.OpenDefs
public import RootBlobImage.Paths

@[expose] public section
noncomputable section
namespace RootBlobImage

theorem joint_factor {X : Type*} [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ M, PositiveLaw G μ ∧ OpenKernel G M ∧ ∀ x y, μ x * M x y = J x y := by
  let μ := fun x => ∑ y, J x y
  have hp : ∀ x, 0 < μ x :=
    fun x => Finset.sum_pos (fun y _ => h.1 x y) Finset.univ_nonempty
  have he : ∀ g ∈ G, ∀ x, μ (g x) = μ x := by
    intro g hg x
    unfold μ
    rw [← Equiv.sum_comp g (J (g x))]
    exact Finset.sum_congr rfl fun y _ => h.2.2 g hg x y
  refine ⟨μ,fun x y => J x y / μ x,⟨hp,h.2.1,he⟩,⟨fun x y => div_pos (h.1 x y) (hp x),?_,?_⟩,?_⟩
  · intro x
    rw [← Finset.sum_div]
    exact div_self (hp x).ne'
  · intro g hg x y
    simp only [h.2.2 g hg,he g hg]
  · exact fun x y => mul_div_cancel₀ _ (hp x).ne'

theorem refresh_open {X : Type*} [Fintype X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (μ : X → ℝ) (h : PositiveLaw G μ)
    (t : ℝ) (hp : 0 < t) (hu : t < 1) : OpenKernel G (refresh μ t) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact add_pos_of_nonneg_of_pos (by split <;> linarith)
      (mul_pos (sub_pos.mpr hu) (h.1 y))
  · intro x
    simp [refresh,Finset.sum_add_distrib,← Finset.mul_sum,h.2.1]
  · intro g hg x y
    simp [refresh,h.2.2 g hg]

theorem refresh_balance {X : Type*} [DecidableEq X]
    (μ : X → ℝ) (t : ℝ) (x y : X) :
    μ x * refresh μ t x y = μ y * refresh μ t y x := by
  by_cases e : x = y
  · rw [e]
  simp [refresh,e,Ne.symm e]
  ring

private theorem refresh_apply {X : Type*} [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (t : ℝ) (M : X → X → ℝ) (x y : X) :
    composeK (refresh μ t) M x y = t * M x y + (1-t) * ∑ z, μ z * M z y := by
  simp [composeK,refresh,add_mul,ite_mul,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]

theorem refresh_product {X : Type*} [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (h : ∑ z, μ z = 1) (s t : ℝ) (x y : X) :
    composeK (refresh μ s) (refresh μ t) x y = refresh μ (s*t) x y := by
  rw [refresh_apply]
  simp only [refresh,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul,h]
  split <;> ring

private theorem outlet_average {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (w : I → ℝ) (hw : ∑ i, w i = 1) (d : I → ℕ) (μ : X → ℝ)
    (t : ℝ) (B : X → X → ℝ) (x y : X) :
    outletLaw w d μ t B x y = μ x * composeK (refresh μ (pathCoefficient w d t)) B x y := by
  let b := ∑ z, μ z * B z y
  simp only [outletLaw,refresh_apply,pathCoefficient]
  change ∑ i, w i * (μ x * (t ^ d i * B x y + (1-t ^ d i) * b)) =
    μ x * ((∑ i, w i * t ^ d i) * B x y + (1 - ∑ i, w i * t ^ d i) * b)
  have he : ∀ i, w i * (μ x * (t ^ d i * B x y + (1-t ^ d i) * b)) =
      w i * (μ x * b) + w i * t ^ d i * (μ x * (B x y - b)) := fun _ => by ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,hw]
  ring

private theorem coefficient_window {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (d : I → ℕ) (δ : ℝ) (hp : 0 < δ) :
    ∃ t, 0 < t ∧ t < 1 ∧ 0 < pathCoefficient w d t ∧
      1 - δ < pathCoefficient w d t ∧ pathCoefficient w d t ≤ 1 := by
  let n := Finset.univ.sup d
  let ε := min δ (1/2)
  let t := 1 - ε / (2 * ((n : ℝ) + 1))
  have hm : 0 < ε := by unfold ε; positivity
  have hu : ε ≤ (1/2 : ℝ) := min_le_right _ _
  have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have ht : 0 < t := sub_pos.mpr ((div_lt_iff₀ hden).mpr (by linarith))
  have ht' : t < 1 := sub_lt_self _ (div_pos hm hden)
  have hb : (n : ℝ) * (1-t) < ε := by
    dsimp only [t]
    rw [sub_sub_cancel, ← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm.le]
  have hmax : ∀ i, d i ≤ n := fun i => Finset.le_sup (f := d) (Finset.mem_univ i)
  have hg := path_coefficient_lower w d n hw hs hmax ht.le ht'.le
  refine ⟨t,ht,ht',by linarith,by linarith [show ε ≤ δ from min_le_left _ _],?_⟩
  exact le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_of_le_one_right (hw i) (pow_le_one₀ ht.le ht'.le))) hs.le

theorem equivariant_lift {I X : Type*} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : I → ℕ) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ t B, PositiveLaw G μ ∧ 0 < t ∧ t < 1 ∧ OpenKernel G (refresh μ t) ∧
      OpenKernel G B ∧ ∀ x y, outletLaw w d μ t B x y = J x y := by
  obtain ⟨μ,M,hμ,hM,hJ⟩ := joint_factor G J h
  let ν := fun y => ∑ x, J x y
  have hn : ∀ y, 0 < ν y :=
    fun y => Finset.sum_pos (fun x _ => h.1 x y) Finset.univ_nonempty
  have hn' : ∑ y, ν y = 1 := by unfold ν; rw [Finset.sum_comm,h.2.1]
  have hn'' : ∀ y, ν y ≤ 1 := fun y => le_trans
    (Finset.single_le_sum (f := ν) (fun x _ => (hn x).le) (Finset.mem_univ y)) hn'.le
  have he : ∀ g ∈ G, ∀ y, ν (g y) = ν y := by
    intro g hg y
    unfold ν
    rw [← Equiv.sum_comp g (fun x => J x (g y))]
    exact Finset.sum_congr rfl fun x _ => h.2.2 g hg x y
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ
    (fun p : X × X => M p.1 p.2) Finset.univ_nonempty
  obtain ⟨t,ht,ht',hc,hgap,hc'⟩ := coefficient_window w hw hs d _ (hM.1 z.1 z.2)
  let c := pathCoefficient w d t
  let B := fun x y => (M x y - (1-c) * ν y) / c
  refine ⟨μ,t,B,hμ,ht,ht',refresh_open G μ hμ t ht ht',⟨?_,?_,?_⟩,?_⟩
  · intro x y
    have hb : M z.1 z.2 ≤ M x y := hz (x,y) (Finset.mem_univ _)
    have hv := mul_le_of_le_one_right (sub_nonneg.mpr hc') (hn'' y)
    apply div_pos _ hc
    dsimp only [c]
    linarith
  · intro x
    simp only [B,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hM.2.1,hn']
    rw [mul_one,sub_sub_cancel,div_self hc.ne']
  · intro g hg x y
    simp only [B,he g hg,hM.2.2 g hg]
  · intro x y
    have hv : ∑ z, μ z * B z y = ν y := by
      simp only [B,← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,hJ,
        ← Finset.sum_mul,hμ.2.1]
      change (ν y - 1 * ((1-c) * ν y)) / c = ν y
      exact (div_eq_iff hc.ne').mpr (by unfold c; ring)
    rw [outlet_average w hs,refresh_apply,hv,← hJ]
    congr 1
    change c * ((M x y - (1-c)*ν y)/c) + (1-c)*ν y = M x y
    rw [mul_div_cancel₀ _ hc.ne',sub_add_cancel]

theorem fork_joint {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (p : I → X → ℝ) (A B : I → X → X → ℝ)
    (hp : ∀ i, PositiveLaw G (p i)) (ha : ∀ i, OpenKernel G (A i))
    (hb : ∀ i, OpenKernel G (B i)) :
    PositiveJoint G (fun x y => ∑ i, w i * ∑ z, p i z * A i z x * B i z y) := by
  have hi : ∃ i, 0 < w i := by
    by_contra! he
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => he i)
    linarith
  obtain ⟨i,hi⟩ := hi
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h : ∀ j, 0 < ∑ z, p j z * A j z x * B j z y := fun j =>
      Finset.sum_pos (fun z _ => mul_pos (mul_pos ((hp j).1 z) ((ha j).1 z x))
        ((hb j).1 z y)) Finset.univ_nonempty
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (h j).le)
      ⟨i,Finset.mem_univ _,mul_pos hi (h i)⟩
  · have hx : ∀ x, (∑ y, ∑ j, w j * ∑ z, p j z * A j z x * B j z y) =
        ∑ j, w j * ∑ z, p j z * A j z x := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [← Finset.mul_sum,(hb j).2.1,mul_one]
    simp only [hx]
    rw [Finset.sum_comm,← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp only [← Finset.mul_sum,(ha j).2.1,mul_one,(hp j).2.1]
  · intro g hg x y
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp g (fun z => p j z * A j z (g x) * B j z (g y))]
    simp only [(ha j).2.2 g hg,(hb j).2.2 g hg,(hp j).2.2 g hg]

end RootBlobImage
end
