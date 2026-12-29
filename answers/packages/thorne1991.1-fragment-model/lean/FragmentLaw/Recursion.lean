module
public import FragmentLaw.Paths
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

theorem collapse (u b w : ℝ) (X Y Z H : Matrix S S ℝ)
    (h : H * (1-u • Y) = 1) :
    (1 - (u • X + b • (Z*H) + w • (X*Y*H))) * (1-u • Y) =
      1 - kernel u b w X Y Z := by
  rw [sub_mul,one_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    mul_assoc Z, mul_assoc (X*Y), h, mul_one, mul_one, mul_sub, mul_one, mul_smul_comm]
  simp only [kernel,smul_sub,smul_smul,sub_smul,sq]
  abel

theorem factor (u b w : ℝ) (X Y Z H A F : Matrix S S ℝ)
    (h : H*(1-u • Y) = 1) (g : (1-u • Y)*H = 1) :
    F = A*H + F*(u • X + b • (Z*H) + w • (X*Y*H)) ↔
      F = A + F*kernel u b w X Y Z := by
  rw [← sub_eq_iff_eq_add,← sub_eq_iff_eq_add (a := F) (b := F*kernel u b w X Y Z)]
  simp only [show ∀ T : Matrix S S ℝ, F - F*T = F*(1-T) from
    fun T => by rw [mul_sub,mul_one]]
  rw [← collapse u b w X Y Z H h,← mul_assoc]
  constructor
  · intro e
    rw [e,mul_assoc,h,mul_one]
  intro e
  rw [← e,mul_assoc _ (1-u • Y),g,mul_one]

theorem positiveForm (u b w : ℝ) (X Y Z A F : Matrix S S ℝ) :
    F = A + F*kernel u b w X Y Z ↔
      ∃ G, F = G + u • (F*X) ∧
        G = A + u • (G*Y) + b • (F*Z) + w • (F*X*Y) := by
  have e : A + F*kernel u b w X Y Z =
      A + u • ((F - u • (F*X))*Y) + b • (F*Z) + w • (F*X*Y) + u • (F*X) := by
    simp only [kernel,mul_add,mul_sub,mul_smul_comm,sub_smul,sub_mul,smul_mul_assoc,smul_sub,
      smul_smul,sq,mul_assoc]
    abel
  rw [e]
  constructor
  · intro h
    exact ⟨F-u • (F*X), (sub_add_cancel _ _).symm, sub_eq_iff_eq_add.mpr h⟩
  rintro ⟨G,p,q⟩
  rw [sub_eq_iff_eq_add.mpr p,← q]
  exact p

theorem solve (r : S → ℕ) (N : ℕ) (cap : ∀ i, r i < N)
    (u b w : ℝ) (X Y Z H A F : Matrix S S ℝ)
    (hx : increasing r X) (hy : increasing r Y) (hz : increasing r Z)
    (law : H = path (u • Y) N) :
    F = A*H + F*(u • X + b • (Z*H) + w • (X*Y*H)) ↔
      F = A * path (kernel u b w X Y Z) N := by
  subst H
  have up : increasing r (u • Y) := by
    intro x y h
    apply hy x y
    intro e
    simp [e] at h
  obtain ⟨a,d⟩ := pathLaw r _ up N cap
  rw [factor u b w X Y Z _ A F a d]
  exact expand r _ (forward r u b w X Y Z hx hy hz) N cap A F

end FragmentLaw
