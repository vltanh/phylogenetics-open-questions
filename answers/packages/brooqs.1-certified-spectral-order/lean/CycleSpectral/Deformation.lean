module

public import CycleSpectral.Projection
public import CycleSpectral.Winding

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

variable {d : ℕ} {F G : Matrix (Fin d) (Fin d) ℝ}

def TwoPlane.signed (p : TwoPlane F) {r s : ℝ} (hr : r*r = 1) (hs : s*s = 1) : TwoPlane F where
  u := r • p.u
  v := s • p.v
  high := p.high
  low := p.low
  eigen_u := by
    change F *ᵥ (r • p.u) = p.high • r • p.u
    rw [mulVec_smul,p.eu,smul_comm]
  eigen_v := by
    change F *ᵥ (s • p.v) = p.low • s • p.v
    rw [mulVec_smul,p.ev,smul_comm]
  unit_u := by
    change (r • p.u) ⬝ᵥ (r • p.u) = 1
    simp [smul_dotProduct,dotProduct_smul,p.uu,hr]
  unit_v := by
    change (s • p.v) ⬝ᵥ (s • p.v) = 1
    simp [smul_dotProduct,dotProduct_smul,p.vv,hs]
  ortho := by
    change (r • p.u) ⬝ᵥ (s • p.v) = 0
    simp [smul_dotProduct,dotProduct_smul,p.uv]
  centered_u := by simp [Centered,← mul_sum,show ∑ j, p.u j = 0 from p.centered_u]
  centered_v := by simp [Centered,← mul_sum,show ∑ j, p.v j = 0 from p.centered_v]
  ordered := p.ordered

lemma TwoPlane.signed_sep (p : TwoPlane F) {δ r s : ℝ} (hr : r*r = 1) (hs : s*s = 1)
    (h : Separated p δ) : Separated (p.signed hr hs) δ := by
  intro w hw hu hv
  change w ⬝ᵥ (r • p.u) = 0 at hu
  change w ⬝ᵥ (s • p.v) = 0 at hv
  rw [dotProduct_smul,smul_eq_mul] at hu hv
  exact h w hw ((mul_eq_zero.mp hu).resolve_left (by intro e; simp [e] at hr))
    ((mul_eq_zero.mp hv).resolve_left (by intro e; simp [e] at hs))

private lemma mixed_area {ε : ℝ} (hε : 0 ≤ ε) {x u : Fin d → ℝ}
    (hx : x ⬝ᵥ x ≤ ε^2) (hu : ∀ i, |u i| ≤ 1) (i j : Fin d) :
    |x i * u j - x j * u i| ≤ 3/2*ε := by
  by_cases hij : i = j
  · subst j; simp; positivity
  have hw : x i^2 + x j^2 ≤ x ⬝ᵥ x := by
    convert sum_le_univ_sum_of_nonneg
      (s := ({i,j} : Finset (Fin d))) (f := fun a => x a ^ 2) (fun _ => sq_nonneg _) using 1
    · simp [hij]
    simp [dotProduct,sq]
  have hq : u i^2 + u j^2 ≤ 2 := by
    have hi : u i^2 ≤ 1^2 := sq_le_sq.mpr (by simpa using hu i)
    have hj : u j^2 ≤ 1^2 := sq_le_sq.mpr (by simpa using hu j)
    linarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith [mul_le_mul (hw.trans hx) hq (by positivity) (sq_nonneg ε),
    sq_nonneg (x i * u i + x j * u j), sq_nonneg ε]

private def blend (p : TwoPlane F) (x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  p.proj x + t • p.res x

private lemma blend_entry (p : TwoPlane F) (x : Fin d → ℝ) (hx : x ⬝ᵥ x = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i) : |blend p x t i| ≤ 1 := by
  have hp : |p.proj x i| ≤ 1 :=
    abs_le_of_sq_le_sq ((entry_sq_le _ i).trans ((p.proj_norm _).trans (by simp [hx]))) zero_le_one
  have hv : |x i| ≤ 1 := abs_le_of_sq_le_sq ((entry_sq_le x i).trans (by simp [hx])) zero_le_one
  have h : blend p x t i = (1-t)*p.proj x i + t*x i := by simp [blend,TwoPlane.res];ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hv ht.1]

lemma rotate_one [NeZero d] (hd : 4 ≤ d) (i : Fin d) : rotateIndex i 1 = i+1 := by
  rw [Fin.add_def]; apply Fin.ext
  change (_ + 1) % d = (_ + (1:Fin d).val) % d
  have h1 : (1:Fin d).val = 1 := by
    change 1 % d = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

private lemma project_path (p : TwoPlane F) (q : TwoPlane G) {ε : ℝ}
    (hε : 0 ≤ ε) (hu : p.res q.u ⬝ᵥ p.res q.u ≤ ε^2)
    (hv : p.res q.v ⬝ᵥ p.res q.v ≤ ε^2) (i j : Fin d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |wedge (blend p q.u t i,blend p q.v t i) (blend p q.u t j,blend p q.v t j) -
      ((q.u ⬝ᵥ p.u)*(q.v ⬝ᵥ p.v) - (q.u ⬝ᵥ p.v)*(q.v ⬝ᵥ p.u)) *
        wedge (points p i) (points p j)| ≤ 3*ε := by
  let u := p.proj q.u
  let v := blend p q.v t
  have hu' (k) : |u k| ≤ 1 := by
    simpa only [blend,zero_smul,add_zero,u] using blend_entry p q.u q.uu
      (t := 0) (by simp) k
  have a := mixed_area hε hu (blend_entry p q.v q.vv ht) i j
  have b := mixed_area hε hv hu' j i
  have h : |t * ((p.res q.u i * v j - p.res q.u j * v i) +
      (p.res q.v j * u i - p.res q.v i * u j))| ≤ 3*ε := by
    rw [abs_mul,abs_of_nonneg ht.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
    exact (abs_add_le _ _).trans (by unfold v; linarith)
  convert h using 2
  simp only [u,v,blend,wedge,points,Pi.add_apply,Pi.smul_apply,smul_eq_mul,TwoPlane.proj]
  ring

theorem deform [NeZero d] (hd : 4 ≤ d) (p : TwoPlane F) (q : TwoPlane G)
    {ε η : ℝ} (hε : 0 ≤ ε) (h₁ : ε ≤ 1/4) (h₂ : 4*ε < η)
    (hu : p.res q.u ⬝ᵥ p.res q.u ≤ ε^2)
    (hv : p.res q.v ⬝ᵥ p.res q.v ≤ ε^2)
    {ord : Equiv.Perm (Fin d)}
    (ho : HasMargin (points p) ord η) :
    AngularOrder (points q) ord := by
  let a := q.u ⬝ᵥ p.u
  let b := q.u ⬝ᵥ p.v
  let c := q.v ⬝ᵥ p.u
  let e := q.v ⬝ᵥ p.v
  have hd' : 3/4 < |a*e-b*c| := p.determinant q hε h₁ hu hv
  have hw (i) : η ≤ |wedge (points p (ord i)) (points p (ord (i+1)))| := by
    simpa only [rotate_one hd] using ho.2 i
  have h := angular_transform hd ho.1 a b c e (abs_pos.mp (by linarith))
  let f := fun (t : ℝ) i => (blend p q.u t i,blend p q.v t i)
  have hs₀ : AngularOrder (f 0) ord := by
    convert h using 1
    ext i <;> simp [f,blend,TwoPlane.proj,points,a,b,c,e,transform]
  have hm t (ht : t ∈ Set.Icc (0 : ℝ) 1) (i) : wedge (f t (ord i)) (f t (ord (i+1))) ≠ 0 := by
    unfold f
    intro hw'
    have hb := project_path p q hε hu hv (ord i) (ord (i+1)) ht
    rw [hw',zero_sub,abs_neg,abs_mul] at hb
    have hpos : 0 ≤ η := by linarith
    have hp := mul_le_mul hd'.le (hw i) hpos (abs_nonneg _)
    unfold a b c e at hp
    linarith
  have hc (i : Fin d) : Continuous fun t => f t i := by
    simp only [f,blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have ha := angular_path f hc hm hs₀
  have heq : f 1 = points q := by
    ext i <;> simp [points,f,blend,TwoPlane.res]
  exact heq ▸ ha

end CycleSpectral
