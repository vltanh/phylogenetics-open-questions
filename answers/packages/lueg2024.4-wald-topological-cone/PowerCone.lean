import Mathlib

noncomputable section
namespace WaldCone
open Finset Filter Topology Set
variable {I : Type*} [Fintype I] [Nonempty I]
abbrev Coord (I : Type*) := I → ℝ

def radius (x : Coord I) : ℝ := univ.sup' univ_nonempty x
theorem le_radius (x : Coord I) (i : I) : x i≤radius x := le_sup' _ (mem_univ i)
theorem radius_attained (x : Coord I) : ∃ i, radius x=x i := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup' (univ_nonempty (α:=I)) x
  exact ⟨i,h⟩

theorem continuous_radius : Continuous (radius (I:=I)) := by
  have h := Continuous.finset_sup' (f:=fun i : I => fun x : Coord I => x i)
    univ_nonempty (fun i _ => continuous_apply i)
  convert h using 1
  funext x
  exact (Finset.sup'_apply (C:=fun _ : Coord I => ℝ) univ_nonempty (fun i : I => fun x : Coord I => x i) x).symm

@[simp] theorem radius_zero : radius (0 : Coord I)=0 := by obtain ⟨i,eq⟩ := radius_attained (0 : Coord I); exact eq

def power (x : Coord I) (t : ℝ) : Coord I := fun i => x i ^ t
theorem radius_power (x : Coord I) (hx : ∀ i,0≤x i) {t : ℝ} (ht : 0≤t) :
    radius (power x t)=(radius x)^t := by
  obtain ⟨i,hi⟩ := radius_attained x
  apply le_antisymm
  · exact sup'_le _ _ fun j _ => Real.rpow_le_rpow (hx j) (le_radius x j) ht
  · rw [hi]; exact le_radius (power x t) i

def changeLevel (x : Coord I) (a b : ℝ) := power x (Real.log b / Real.log a)
theorem exponent_pos {a b : ℝ} (ha : a∈Set.Ioo 0 1) (hb : b∈Set.Ioo 0 1) : 0<Real.log b/Real.log a :=
  div_pos_of_neg_of_neg (Real.log_neg hb.1 hb.2) (Real.log_neg ha.1 ha.2)

theorem change_radius (x : Coord I) (hx : ∀i,0≤x i) {a b : ℝ}
    (eq : radius x=a) (ha : a∈Set.Ioo 0 1) (hb : b∈Set.Ioo 0 1) : radius (changeLevel x a b)=b := by
  rw [changeLevel,radius_power x hx (exponent_pos ha hb).le,eq,Real.rpow_def_of_pos ha.1]
  have n := (Real.log_neg ha.1 ha.2).ne
  rw [show Real.log a * (Real.log b / Real.log a)=Real.log b by field_simp,Real.exp_log hb.1]

omit [Fintype I] [Nonempty I] in
theorem change_back (x : Coord I) (hx : ∀i, 0≤x i) {a b : ℝ} (ha : a∈Set.Ioo 0 1) (hb : b∈Set.Ioo 0 1) :
    changeLevel (changeLevel x a b) b a=x := by
  funext i
  unfold changeLevel power
  rw [←Real.rpow_mul (hx i)]
  have h := (Real.log_neg ha.1 ha.2).ne
  have k := (Real.log_neg hb.1 hb.2).ne
  rw [show Real.log b/Real.log a*(Real.log a/Real.log b)=1 by field_simp,Real.rpow_one]

structure Model (I : Type*) [Fintype I] [Nonempty I] where
  space : Set (Coord I)
  apex : (0 : Coord I)∈space
  nonneg : ∀ x ∈ space, ∀ i, 0≤x i
  below : ∀ x ∈ space, radius x < 1
  action : ∀ x ∈ space, ∀ t : ℝ, 0<t → power x t ∈ space

variable (M : Model I) (a : ℝ)
abbrev Model.Point := ↥M.space
def Link : Set (Coord I) := {x | x∈M.space ∧ radius x=a}

theorem radius_nonnegative (x : M.Point) : 0≤radius x.val := by
  obtain ⟨i,hi⟩ := radius_attained x.val
  exact hi ▸ M.nonneg _ x.property i

theorem apex_iff (x : M.Point) : radius x.val=0 ↔ x.val=0 := by
  constructor
  · intro h; ext i
    exact le_antisymm ((le_radius x.val i).trans_eq h) (M.nonneg _ x.property i)
  · intro h; rw [h,radius_zero]

/-- Geometric realization of the height-[0,1) cone. At height s the second coordinate is s • k.
The apex remains a single point. -/
def Cone : Set (ℝ × Coord I) := {p | p.1∈Set.Ico 0 1 ∧
  ((p.1=0 ∧ p.2=0) ∨ ∃ k∈Link M a,p.1>0 ∧ p.2=p.1 • k)}

def forward (x : M.Point) : ℝ × Coord I :=
  (radius x.val, radius x.val • changeLevel x.val (radius x.val) a)

theorem forward_mem {a : ℝ} (ha : a∈Set.Ioo 0 1) (x : M.Point) : forward M a x∈Cone M a := by
  have lo := radius_nonnegative M x
  have hi := M.below _ x.property
  refine ⟨⟨lo,hi⟩,?_⟩
  by_cases eq : radius x.val=0
  · exact Or.inl ⟨eq,by simp [forward,eq]⟩
  · have hp : radius x.val∈Set.Ioo 0 1 := ⟨lt_of_le_of_ne lo (Ne.symm eq),hi⟩
    exact Or.inr ⟨_,⟨M.action _ x.property _ (exponent_pos hp ha),
      change_radius _ (M.nonneg _ x.property) rfl hp ha⟩,hp.1,rfl⟩

def backward (p : Cone M a) : Coord I :=
  if p.val.1=0 then 0 else changeLevel (p.val.1⁻¹ • p.val.2) a p.val.1

theorem backward_spec {a : ℝ} (ha : a∈Set.Ioo 0 1) (p : Cone M a) :
    backward M a p∈M.space ∧ radius (backward M a p)=p.val.1 := by
  rcases p.property.2 with ⟨eq,_⟩|⟨k,hk,pos,eq⟩
  · simp [backward,eq,M.apex]
  · have hs : p.val.1∈Set.Ioo 0 1 := ⟨pos,p.property.1.2⟩
    simp only [backward,if_neg pos.ne',eq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
    exact ⟨M.action _ hk.1 _ (exponent_pos ha hs),change_radius _ (M.nonneg _ hk.1) hk.2 ha hs⟩

def coneEquiv {a : ℝ} (ha : a∈Set.Ioo 0 1) : M.Point ≃ Cone M a where
  toFun x := ⟨forward M a x,forward_mem M ha x⟩
  invFun p := ⟨backward M a p,(backward_spec M ha p).1⟩
  left_inv x := by
    apply Subtype.ext
    by_cases h : radius x.val=0
    · simpa [backward,forward,h] using ((apex_iff M x).1 h).symm
    · have hs : radius x.val∈Set.Ioo 0 1 := ⟨lt_of_le_of_ne (radius_nonnegative M x) (Ne.symm h),M.below _ x.property⟩
      simpa only [backward,forward,if_neg h,smul_smul,inv_mul_cancel₀ h,one_smul] using
        change_back x.val (M.nonneg _ x.property) hs ha
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact (backward_spec M ha p).2
    · change radius (backward M a p) • changeLevel (backward M a p) (radius (backward M a p)) a=p.val.2
      rw [(backward_spec M ha p).2]
      rcases p.property.2 with ⟨eq,eq2⟩|⟨k,hk,pos,eq⟩
      · rw [eq,eq2,zero_smul]
      · have hs : p.val.1∈Set.Ioo 0 1 := ⟨pos,p.property.1.2⟩
        simp only [backward,if_neg pos.ne',eq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul,
          change_back k (M.nonneg _ hk.1) ha hs]


theorem continuous_forward {a : ℝ} (ha : a∈Set.Ioo 0 1) : Continuous (forward M a) := by
  have r : Continuous (fun x : M.Point => radius x.val) := continuous_radius.comp continuous_subtype_val
  apply r.prodMk
  apply continuous_pi; intro i
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases h : radius x.val=0
  · change Tendsto (fun z : M.Point => radius z.val * changeLevel z.val (radius z.val) a i) (𝓝 x)
      (𝓝 (radius x.val * changeLevel x.val (radius x.val) a i))
    rw [h,zero_mul]
    have bound (z : M.Point) : 0 ≤ radius z.val * changeLevel z.val (radius z.val) a i ∧
        radius z.val * changeLevel z.val (radius z.val) a i ≤ radius z.val := by
      rcases (forward_mem M ha z).2 with ⟨e,_⟩|⟨k,hk,hp,eq⟩
      · change radius z.val=0 at e; simp [e]
      · change radius z.val • changeLevel z.val (radius z.val) a = radius z.val • k at eq
        have E := congrFun eq i; change radius z.val * _=radius z.val*k i at E
        rw [E]
        exact ⟨mul_nonneg hp.le (M.nonneg _ hk.1 _),mul_le_of_le_one_right hp.le
          ((le_radius _ _).trans (hk.2.le.trans ha.2.le))⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ▸ r.continuousAt.tendsto)
      (fun z => (bound z).1) (fun z => (bound z).2)
  · have hp : radius x.val∈Set.Ioo 0 1 := ⟨lt_of_le_of_ne (radius_nonnegative M x) (Ne.symm h),M.below _ x.property⟩
    have ig : ContinuousAt (fun z : M.Point => Real.log a / Real.log (radius z.val)) x :=
      continuousAt_const.div (r.continuousAt.log h) (Real.log_neg hp.1 hp.2).ne
    exact r.continuousAt.mul (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.rpow
      ig.tendsto (Or.inr (exponent_pos hp ha)))

theorem continuous_backward {a : ℝ} (ha : a∈Set.Ioo 0 1) : Continuous (backward M a) := by
  have height : Continuous (fun p : Cone M a => p.val.1) := continuous_fst.comp continuous_subtype_val
  apply continuous_pi; intro i
  apply continuous_iff_continuousAt.mpr; intro p
  by_cases h : p.val.1=0
  · change Tendsto (fun q : Cone M a => backward M a q i) _ (𝓝 (backward M a p i))
    simp only [backward,h,if_pos rfl,Pi.zero_apply]
    change Tendsto (fun q : Cone M a => backward M a q i) _ (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ▸ height.continuousAt.tendsto)
      (fun q => M.nonneg _ (backward_spec M ha q).1 i)
      (fun q => (le_radius _ _).trans_eq (backward_spec M ha q).2)
  · have hs : p.val.1∈Set.Ioo 0 1 := ⟨lt_of_le_of_ne p.property.1.1 (Ne.symm h),p.property.1.2⟩
    have ig : ContinuousAt (fun q : Cone M a => Real.log q.val.1 / Real.log a) p :=
      (height.continuousAt.log h).div_const _
    have base : ContinuousAt (fun q : Cone M a => q.val.1⁻¹ * q.val.2 i) p :=
      (height.continuousAt.inv₀ h).mul ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    have aux := base.tendsto.rpow ig.tendsto (Or.inr (exponent_pos ha hs))
    apply (show ContinuousAt (fun q : Cone M a => (q.val.1⁻¹*q.val.2 i)^(Real.log q.val.1/Real.log a)) p from aux).congr_of_eventuallyEq
    filter_upwards [height.continuousAt.tendsto.eventually_ne h] with q hq
    simp [backward,hq,changeLevel,power]

def coneHomeomorph {a : ℝ} (ha : a∈Set.Ioo 0 1) : M.Point ≃ₜ Cone M a where
  toEquiv := coneEquiv M ha
  continuous_toFun := (continuous_forward M ha).subtype_mk _
  continuous_invFun := (continuous_backward M ha).subtype_mk _

end WaldCone
