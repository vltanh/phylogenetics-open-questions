module
public import WeightedFit.Unequal
@[expose] public section
namespace WeightedFit

/-- The two singleton pendants equal the adjacent cherry-to-singleton paths. -/
def catMatched (l : Six) : Prop :=
  l 0 = l 1 ∧ l 4 = l 5 ∧ l 2 = l 0 + l 6 ∧ l 3 = l 4 + l 8

lemma cat_matched_transfer {l m : Six} (hl : Positive l)
    (hm : catMatched l) (h : catSame l m) : catMatched m := by
  obtain ⟨ha,he,hc,hd⟩ := hm
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h6 := h 6; have h9 := h 9; have h10 := h 10; have h14 := h 14
  norm_num [catI,catP] at h0 h1 h2 h6 h9 h10 h14
  have hma : m 0=m 1 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hl 7))
    rw [ha] at h6
    nlinarith only [h6,h10]
  have hme : m 4=m 5 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hl 6))
    have h1e := h1
    rw [he] at h1e
    nlinarith only [h1e,h2]
  have hmc : m 2=m 0+m 6 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 8) _ (ne_of_gt (hl 8))
    rw [hc] at h14
    nlinarith only [h9,h14]
  have hmd : m 3=m 4+m 8 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hl 6))
    rw [hd] at h0
    nlinarith only [h0,h1]
  exact ⟨hma,hme,hmc,hmd⟩

lemma cat_kernel_matched {l d : Six} (hp : Positive l)
    (hl : catMatched l) (hd : catMatched d) (hx : d 6=0)
    (h : catSame l d) : ∀ i, d i=0 := by
  obtain ⟨hla,hle,hlc,hld⟩ := hl
  obtain ⟨hda,hde,hdc,hdd⟩ := hd
  have h0 := h 0; have h3 := h 3; have h5 := h 5; have h6 := h 6
  norm_num [catI,catP] at h0 h3 h5 h6
  have hdb : d 1=d 0 := hda.symm
  have hdf : d 5=d 4 := hde.symm
  have hdc' : d 2=d 0 := by rw [hdc,hx]; ring
  have hlb : l 1=l 0 := hla.symm
  have hlf : l 5=l 4 := hle.symm
  rw [hdb,hdc',hdd,hx] at h0
  rw [hlb,hld,hdb,hdd,hx] at h3
  rw [hlc,hld,hdc',hdd,hx] at h6
  have hL : 3*d 0+d 4+d 8+d 7=0 := by
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hp 6))
    nlinarith only [h0]
  have hA : l 7*(d 0+d 4+d 8)=d 7*(l 0+l 4+l 6+l 8) := by
    nlinarith only [h6]
  have hB : (l 6+l 7)*(d 0+d 4+d 8)=d 7*(l 0+l 4+l 8) := by
    nlinarith only [h3]
  have hS : d 0+d 4+d 8 = -d 7 := by
    have hh : l 6*(d 0+d 4+d 8+d 7)=0 := by nlinarith only [hA,hB]
    have hz := scalar_mul_zero hh (ne_of_gt (hp 6))
    linarith only [hz]
  have hyprod : (l 0+l 4+l 6+l 7+l 8)*d 7=0 := by
    rw [hS] at hA
    nlinarith only [hA]
  have hy : d 7=0 := scalar_mul_zero hyprod (ne_of_gt (by
    linarith [hp 0,hp 4,hp 6,hp 7,hp 8]))
  have ha : d 0=0 := by linarith only [hL,hS]
  have he : d 4= -d 8 := by linarith only [ha,hy,hS]
  have hzprod : (l 0+l 4+l 6+l 7+l 8)*d 8=0 := by
    rw [hlb,hlf,hdb,hdf,hx,hy,ha,he] at h5
    nlinarith only [h5]
  have hz : d 8=0 := scalar_mul_zero hzprod (ne_of_gt (by
    linarith [hp 0,hp 4,hp 6,hp 7,hp 8]))
  intro i
  fin_cases i <;> simp_all

/-- A second rigid six-caterpillar chart, including equal end cherries. -/
theorem cat_rigid_matched {l m : Six} (hl : Positive l) (hm : Positive m)
    (hmat : catMatched l) (h : catSame l m) : Homothetic l m := by
  have hmm := cat_matched_transfer hl hmat h
  let r := m 6/l 6
  let d : Six := fun i => m i-r*l i
  have hx : d 6=0 := by
    dsimp [d,r]
    rw [div_mul_cancel₀ _ (ne_of_gt (hl 6))]
    ring
  have hdm : catMatched d := by
    obtain ⟨hla,hle,hlc,hld⟩ := hmat
    obtain ⟨hma,hme,hmc,hmd⟩ := hmm
    dsimp [catMatched,d]
    constructor
    · rw [hla,hma]
    constructor
    · rw [hle,hme]
    constructor
    · rw [hlc,hmc]; ring
    · rw [hld,hmd]; ring
  have hz := cat_kernel_matched hl hmat hdm hx (catSame_submul h r)
  have hs : ∀ i, m i=r*l i := by
    intro i
    have hh := hz i
    change m i-r*l i=0 at hh
    linarith
  exact ⟨r,scale_positive hl hm hs,hs⟩

end WeightedFit
