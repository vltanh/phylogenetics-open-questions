import ConeQuotient
import ProductSlices

noncomputable section
namespace WaldCone
open Filter Topology Set
variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- Store zeros on the diagonal in the coordinate vector. The corresponding
covariance matrix has diagonal one. -/
def cov (x : Coord (A×A)) (i j : A) : ℝ := if i=j then 1 else x (i,j)

def FourPoint (x : Coord (A×A)) := ∀ i j k l : A,
    min (cov x i k * cov x j l) (cov x i l * cov x j k) ≤ cov x i j * cov x k l

def ClosedBody (A : Type*) [DecidableEq A] : Set (Coord (A×A)) :=
  {x | x∈Icc 0 1 ∧ (∀ i, x (i,i)=0) ∧ (∀ i j, x (i,j)=x (j,i)) ∧ FourPoint x}

omit [Fintype A] [Nonempty A] in
theorem continuous_cov (i j : A) : Continuous (fun x : Coord (A×A) => cov x i j) := by
  by_cases eq : i=j
  · simpa [cov,eq] using (continuous_const : Continuous (fun _ : Coord (A×A) => (1:ℝ)))
  · simpa [cov,eq] using continuous_apply (i,j)

omit [Fintype A] [Nonempty A] in
theorem compact_body : IsCompact (ClosedBody A) := by
  have diag : IsClosed {x : Coord (A×A) | ∀i, x (i,i)=0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply (i,i)) continuous_const
  have sym : IsClosed {x : Coord (A×A) | ∀ i j, x (i,j)=x (j,i)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (continuous_apply _) (continuous_apply _)
  have four : IsClosed {x : Coord (A×A) | FourPoint x} := by
    simp only [FourPoint,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun l =>
      isClosed_le (((continuous_cov i k).mul (continuous_cov j l)).min
        ((continuous_cov i l).mul (continuous_cov j k))) ((continuous_cov i j).mul (continuous_cov k l))
  exact (isCompact_Icc (α:=Coord (A×A))).inter_right (diag.inter (sym.inter four))

omit [Fintype A] [Nonempty A] in
theorem zero_in_body : (0 : Coord (A×A))∈ClosedBody A := by
  refine ⟨⟨le_rfl,fun i => by simp⟩,by simp,by simp,?_⟩
  intro i j k l
  by_cases u : i=k <;> by_cases v : j=l <;> by_cases w : i=l <;> by_cases t : j=k <;>
    by_cases h : i=j <;> by_cases e : k=l <;> simp_all [cov]

omit [Fintype A] [Nonempty A] in
theorem power_body {x : Coord (A×A)} (h : x∈ClosedBody A) {t : ℝ} (ht : 0<t) :
    power x t∈ClosedBody A := by
  obtain ⟨box,diagonal,symm,four⟩ := h
  have nn (i j : A) : 0≤cov x i j := by
    by_cases eq : i=j
    · simp [cov,eq]
    · simpa [cov,eq] using box.1 (i,j)
  have pwr (i j : A) : cov (power x t) i j=(cov x i j)^t := by by_cases eq : i=j <;> simp [cov,power,eq]
  refine ⟨⟨fun i => Real.rpow_nonneg (box.1 i) _,fun i => Real.rpow_le_one (box.1 i) (box.2 i) ht.le⟩,
    fun i => by simp [power,diagonal,Real.zero_rpow ht.ne'],fun i j => by simp [power,symm i j],?_⟩
  intro i j k l
  simp only [pwr,←Real.mul_rpow (nn _ _) (nn _ _)]
  by_cases le : cov x i k*cov x j l ≤ cov x i l*cov x j k
  · rw [min_eq_left (Real.rpow_le_rpow (mul_nonneg (nn _ _) (nn _ _)) le ht.le)]
    exact Real.rpow_le_rpow (mul_nonneg (nn _ _) (nn _ _)) (by simpa [min_eq_left le] using four i j k l) ht.le
  · have ge := le_of_not_ge le
    rw [min_eq_right (Real.rpow_le_rpow (mul_nonneg (nn _ _) (nn _ _)) ge ht.le)]
    exact Real.rpow_le_rpow (mul_nonneg (nn _ _) (nn _ _)) (by simpa [min_eq_right ge] using four i j k l) ht.le

/-- The open edge-product space excludes a correlation of one between distinct taxa. -/
def waldModel (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] : Model (A×A) where
  space := {x | x∈ClosedBody A ∧ radius x<1}
  apex := ⟨zero_in_body,by simp⟩
  nonneg _ h := h.1.1.1
  below _ h := h.2
  action x h t ht := ⟨power_body h.1 ht,by
    rw [radius_power x h.1.1.1 ht.le]
    obtain ⟨i,eq⟩ := radius_attained x
    exact Real.rpow_lt_one (eq ▸ h.1.1.1 i) h.2 ht⟩

theorem compact_link {a : ℝ} (ha : a∈Ioo 0 1) : IsCompact (Link (waldModel A) a) := by
  have eq : Link (waldModel A) a=ClosedBody A ∩ {x | radius x=a} := by
    ext x
    change ((x∈ClosedBody A ∧ radius x<1) ∧ radius x=a) ↔ x∈ClosedBody A ∧ radius x=a
    constructor
    · rintro ⟨⟨h,_⟩,e⟩; exact ⟨h,e⟩
    · rintro ⟨h,e⟩; exact ⟨⟨h,e ▸ ha.2⟩,e⟩
  rw [eq]; exact compact_body.inter_right (isClosed_eq continuous_radius continuous_const)

def wald_homeomorph {a : ℝ} (ha : a∈Ioo 0 1) :
    (waldModel A).Point ≃ₜ Cone (waldModel A) a := coneHomeomorph _ ha



def star (a : ℝ) (p : A×A) : ℝ := if p.1=p.2 then 0 else a

omit [Fintype A] [Nonempty A] in
theorem star_body {a : ℝ} (ha : a∈Icc 0 1) : star (A:=A) a∈ClosedBody A := by
  have aa : a*a≤a := mul_le_of_le_one_right ha.1 ha.2
  refine ⟨⟨fun ⟨i,j⟩ => by by_cases e : i=j <;> simp [star,e,ha.1],
    fun ⟨i,j⟩ => by by_cases e : i=j <;> simp [star,e,ha.2]⟩,by simp [star],
    fun i j => by simp [star,eq_comm],?_⟩
  intro i j k l
  by_cases u : i=k <;> by_cases v : j=l <;> by_cases w : i=l <;> by_cases t : j=k <;>
    by_cases h : i=j <;> by_cases e : k=l <;> simp_all [cov,star,min_le_iff]
  all_goals nlinarith [ha.1,ha.2]

theorem link_nonempty [Nontrivial A] {a : ℝ} (ha : a∈Ioo 0 1) : (Link (waldModel A) a).Nonempty := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne A
  have eq : radius (star (A:=A) a)=a := by
    apply le_antisymm
    · apply Finset.sup'_le; intro p _; by_cases u : p.1=p.2 <;> simp [star,u,ha.1.le]
    · simpa [star,ne] using le_radius (star (A:=A) a) (i,j)
  exact ⟨_,⟨star_body ⟨ha.1.le,ha.2.le⟩,by rw [eq]; exact ha.2⟩,eq⟩

theorem one_taxon [Subsingleton A] (x : (waldModel A).Point) : x.val=0 := by
  funext p
  obtain ⟨i,j⟩ := p
  rw [Subsingleton.elim j i]
  exact x.property.1.2.1 i


/-- Source slice height for one of the two ordered representatives of each pair. -/
def distinctPairs (A : Type*) [Fintype A] [LinearOrder A] :=
  Finset.univ.filter (fun p : A×A => p.1<p.2)

theorem wald_slice_unique {B : Type*} [Fintype B] [Nonempty B] [LinearOrder B]
    (x : (waldModel B).Point) (nonapex : x.val≠0) {a : ℝ} (ha : a∈Ioo 0 1) :
    ∃! t : ℝ, 0<t ∧ score (distinctPairs B) (power x.val t)=a := by
  have box (i : B×B) : x.val i∈Ico 0 1 := ⟨(waldModel B).nonneg _ x.property i,
    (le_radius _ _).trans_lt ((waldModel B).below _ x.property)⟩
  apply unique_product_slice _ _ box _ ha
  have nz : ∃ p, x.val p≠0 := by by_contra! h; exact nonapex (funext h)
  obtain ⟨⟨i,j⟩,h⟩ := nz
  have ne : i ≠ j := by rintro rfl; exact h (x.property.1.2.1 i)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨(i,j),by simp [distinctPairs,lt],lt_of_le_of_ne (box _).1 (Ne.symm h)⟩
  · exact ⟨(j,i),by simp [distinctPairs,gt],by
      rw [x.property.1.2.2.1 j i]; exact lt_of_le_of_ne (box _).1 (Ne.symm h)⟩

theorem forest_cone_quotient [Nontrivial A] {a : ℝ} (ha : a∈Ioo 0 1) :
    IsQuotientMap (collapse (waldModel A) a) :=
  collapse_isQuotientMap _ _ (compact_link ha) (link_nonempty ha)

/-- Raising every edge transmission to t changes a nonempty or empty path
product by precisely the same power, including zero boundary weights. -/
theorem path_products_power {E : Type*} (path : Finset E) (q : E → ℝ)
    (nonneg : ∀ e∈path, 0≤q e) (t : ℝ) :
    (∏ e∈path, q e)^t = ∏ e∈path, (q e)^t :=
  (Real.finset_prod_rpow path q nonneg t).symm

/-- The zero-diagonal covariance vector of the three labelled vertices on a path
whose two edges have transmission 1/2. -/
def chain (p : Fin 3×Fin 3) : ℝ :=
  if p.1=p.2 then 0 else if p.1=1 ∨ p.2=1 then 1/2 else 1/4

theorem chain_in_wald : chain∈(waldModel (Fin 3)).space := by
  have box (p : Fin 3×Fin 3) : 0≤chain p ∧ chain p<1 := by
    unfold chain; split_ifs <;> norm_num
  refine ⟨⟨⟨fun i => (box i).1,fun i => (box i).2.le⟩,by simp [chain],fun i j => by simp [chain,eq_comm,or_comm],?_⟩,?_⟩
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [cov,chain,Fin.isValue]
  · obtain ⟨i,eq⟩ := radius_attained chain
    exact eq ▸ (box i).2

theorem chain_outward {t : ℝ} (ht : 1<t) : t • chain ∉ (waldModel (Fin 3)).space := by
  intro H
  have h := H.1.2.2.2 0 2 1 1
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  norm_num [cov,chain,n01,n12,n02,n12.symm,n01.symm,n02.symm] at h
  nlinarith [mul_pos (sub_pos.mpr ht) (show 0<t by linarith)]

end WaldCone
