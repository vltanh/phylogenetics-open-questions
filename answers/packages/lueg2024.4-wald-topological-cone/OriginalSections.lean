import ForestCone

noncomputable section
namespace WaldCone
open Filter Topology Set
variable {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]

def productSection (a : ℝ) : Set (Coord (A×A)) :=
  {x | x∈(waldModel A).space ∧ score (distinctPairs A) x=a}

private theorem score_bound {I : Type*} (S : Finset I) (x : Coord I)
    (hx : ∀ i, x i∈Icc 0 1) : 0≤score S x ∧ ∀i∈S, x i≤score S x := by
  classical
  have small (T : Finset I) : ∏i∈T,(1-x i) ≤ 1 := Finset.prod_le_one
    (fun i _ => sub_nonneg.mpr (hx i).2) (fun i _ => sub_le_self _ (hx i).1)
  refine ⟨sub_nonneg.mpr (small S),?_⟩
  intro i hi
  have prod := Finset.prod_erase_mul S (fun j => 1-x j) hi
  have b := mul_le_mul_of_nonneg_right (small (S.erase i)) (sub_nonneg.mpr (hx i).2)
  rw [prod,one_mul] at b
  unfold score; linarith

theorem radius_le_score {x : Coord (A×A)} (hx : x∈ClosedBody A) : radius x≤score (distinctPairs A) x := by
  have bound := score_bound (distinctPairs A) x (fun i => ⟨hx.1.1 i,hx.1.2 i⟩)
  obtain ⟨⟨i,j⟩,eq⟩ := radius_attained x
  rw [eq]
  rcases lt_trichotomy i j with h|h|h
  · exact bound.2 _ (by simp [distinctPairs,h])
  · subst j; rw [hx.2.1 i]; exact bound.1
  · rw [hx.2.2.1 i j]; exact bound.2 _ (by simp [distinctPairs,h])

theorem compact_productSection {a : ℝ} (ha : a∈Ioo 0 1) : IsCompact (productSection (A:=A) a) := by
  have eq : productSection (A:=A) a=ClosedBody A ∩ {x | score (distinctPairs A) x=a} := by
    ext x
    change ((x∈ClosedBody A ∧ radius x<1) ∧ _=a) ↔ x∈ClosedBody A ∧ _=a
    constructor
    · rintro ⟨⟨h,_⟩,s⟩; exact ⟨h,s⟩
    · rintro ⟨h,s⟩; exact ⟨⟨h,(radius_le_score h).trans_lt (s ▸ ha.2)⟩,s⟩
  have con : Continuous (score (distinctPairs A)) := continuous_const.sub
    (continuous_finset_prod _ fun i _ => continuous_const.sub (continuous_apply i))
  rw [eq]; exact compact_body.inter_right (isClosed_eq con continuous_const)

private theorem posRadius {a : ℝ} (ha : a∈Ioo 0 1) (x : productSection (A:=A) a) :
    radius x.val∈Ioo 0 1 := by
  let p : (waldModel A).Point := ⟨x.val,x.property.1⟩
  refine ⟨lt_of_le_of_ne (radius_nonnegative _ p) ?_,x.property.1.2⟩
  intro h
  have e : x.val=0 := (apex_iff _ p).1 h.symm
  have s := x.property.2
  rw [e] at s; simp [score] at s
  linarith [ha.1]

def normalizeSection {a b : ℝ} (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1)
    (x : productSection (A:=A) a) : Link (waldModel A) b := by
  have r := posRadius ha x
  refine ⟨changeLevel x.val (radius x.val) b,?_,?_⟩
  · exact (waldModel A).action _ x.property.1 _ (exponent_pos r hb)
  · exact change_radius _ ((waldModel A).nonneg _ x.property.1) rfl r hb

theorem normalizeSection_bijective {a b : ℝ} (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1) :
    Function.Bijective (normalizeSection (A:=A) ha hb) := by
  let M := waldModel A
  have restore (x : productSection (A:=A) a) :
      changeLevel (normalizeSection ha hb x).val b (radius x.val)=x.val :=
    change_back _ (M.nonneg x.val x.property.1) (posRadius ha x) hb
  constructor
  · intro x y eq
    let k : M.Point := ⟨(normalizeSection ha hb y).val,(normalizeSection ha hb y).property.1⟩
    have posk : k.val≠0 := fun h => hb.1.ne (by
      have R := (normalizeSection ha hb y).property.2
      change (normalizeSection ha hb y).val=0 at h
      rwa [h,radius_zero] at R)
    obtain ⟨t,_,unique⟩ := wald_slice_unique k posk ha
    have rx := restore x
    rw [eq] at rx
    have ry := restore y
    let exponent (z : productSection (A:=A) a) := Real.log (radius z.val)/Real.log b
    have ex : exponent x=t := unique _ ⟨exponent_pos hb (posRadius ha x),by
      change score _ (changeLevel _ b (radius x.val))=a; rw [rx]; exact x.property.2⟩
    have ey : exponent y=t := unique _ ⟨exponent_pos hb (posRadius ha y),by
      change score _ (changeLevel _ b (radius y.val))=a; rw [ry]; exact y.property.2⟩
    exact Subtype.ext (rx.symm.trans ((congrArg (power k.val) (ex.trans ey.symm)).trans ry))
  · intro k
    let p : M.Point := ⟨k.val,k.property.1⟩
    have ne : p.val≠0 := fun e => hb.1.ne (by have h := k.property.2; change k.val=0 at e; rwa [e,radius_zero] at h)
    obtain ⟨t,⟨pt,level⟩,_⟩ := wald_slice_unique p ne ha
    let x : productSection (A:=A) a := ⟨power k.val t,M.action _ k.property.1 _ pt,level⟩
    have rad : radius x.val=b^t := (radius_power k.val (M.nonneg _ k.property.1) pt.le).trans (congrArg (fun r : ℝ => r^t) k.property.2)
    apply Exists.intro x
    apply Subtype.ext
    change power (power k.val t) (Real.log b/Real.log (radius x.val))=k.val
    rw [rad,Real.log_rpow hb.1]
    funext i
    change (k.val i ^ t) ^ _= k.val i
    rw [←Real.rpow_mul (M.nonneg _ k.property.1 i)]
    have bl := (Real.log_neg hb.1 hb.2).ne
    rw [show t*(Real.log b/(t*Real.log b))=1 by field_simp [pt.ne'],Real.rpow_one]

def sectionHomeomorph {a b : ℝ} (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1) :
    productSection (A:=A) a ≃ₜ Link (waldModel A) b := by
  let e := Equiv.ofBijective (normalizeSection (A:=A) ha hb) (normalizeSection_bijective ha hb)
  haveI := isCompact_iff_compactSpace.mp (compact_productSection (A:=A) ha)
  have con : Continuous e := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    have r := posRadius ha x
    have cr := continuous_radius.comp (continuous_subtype_val (p:=fun z => z∈productSection (A:=A) a))
    have exp : ContinuousAt (fun y : productSection (A:=A) a => Real.log b/Real.log (radius y.val)) x :=
      continuousAt_const.div (cr.continuousAt.log r.1.ne') (Real.log_neg r.1 r.2).ne
    exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.rpow exp.tendsto
      (Or.inr (exponent_pos r hb))
  exact e.toHomeomorphOfContinuousClosed con con.isClosedMap

end WaldCone
