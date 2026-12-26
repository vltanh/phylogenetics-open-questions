module
public import FragmentLaw.Inversion
public import FragmentLaw.TileDefs
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

theorem edgeFlux {A : Type} (π : A → ℝ) (g : A → A → ℝ) (scale : ℝ)
    (h : ∀ x y, g x y = g y x) (R : A → A)
    (symm : ∀ x y, g (R x) (R y) = g x y) (preserve : ∀ x, π (R x) = π x) :
    balanced π (hit π g scale) ∧ invariant R (hit π g scale) := by
  constructor
  · intro x y
    simp only [hit,Matrix.of_apply,h x y]
    ring
  intro x y
  simp only [hit,Matrix.of_apply,preserve,symm]

variable {A S : Type} (R : A → A) (T : S → S) (π : A → ℝ) (σ : S → ℝ)
  (K : Matrix A A ℝ) (L : Matrix S S ℝ)

theorem reverseEnds (a : Function.Involutive R) (b : Function.Involutive T)
    (p : ∀ x, π (R x) = π x) (q : ∀ x, σ (T x) = σ x) :
    Function.Involutive (rev R T) ∧ ∀ x, wt π σ (rev R T x) = wt π σ x := by
  constructor
  · rintro ⟨i,j,k⟩
    simp only [rev,a i,b j,a k]
  intro x
  simp only [wt,rev,p,q]
  ring

theorem tileBalance (a : balanced π K) (b : balanced σ L)
    (c : invariant R K) (d : invariant T L) :
    balanced (wt π σ) (outer K L) ∧ invariant (rev R T) (outer K L) := by
  constructor
  · rintro ⟨i,j,k⟩ ⟨x,y,z⟩
    simp only [outer,wt,Matrix.of_apply]
    calc
      _ = (π i*K i x)*(σ j*L j y)*(π k*K k z) := by ring
      _ = _ := by rw [a i x,b j y,a k z]; ring
  intro x y
  simp only [outer,rev,Matrix.of_apply,c _ _,d _ _]
  ring

theorem tileMass [Fintype A] [Fintype S] (a : ∀ x, (∑ y, K x y) = 1)
    (b : ∀ x, (∑ y, L x y) = 1) (x : A × S × A) :
    ∑ y, outer K L x y = 1 := by
  simp only [Fintype.sum_prod_type,outer,Matrix.of_apply,← mul_sum,a,b,mul_one]

theorem mixture {C : Type} [Fintype C] [Fintype S] (w : C → ℝ)
    (P : C → Matrix S S ℝ) (hw : (∑ c, w c) = 1)
    (mass : ∀ c i, (∑ j, P c i j) = 1) (bal : ∀ c, balanced σ (P c)) :
    (∀ x y, joint w σ P x y = joint w σ P y x) ∧
      ∀ x, (∑ y, joint w σ P x y) = σ x := by
  constructor
  · intro x y
    exact sum_congr rfl fun c _ => congrArg (w c * ·) (bal c x y)
  intro x
  simp only [joint,Matrix.of_apply]
  rw [sum_comm]
  simp only [← mul_sum,mass,mul_one,← sum_mul,hw,one_mul]

end FragmentLaw
