module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem hull_nonempty (B : Block) (f : ℕ → ℝ) :
    {v : ℝ | ∃ a c : ℕ, a ≤ c ∧ c ≤ B.b ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1,
      (1-θ)*a+θ*c=B.b*B.q ∧ v=(1-θ)*f a+θ*f c}.Nonempty := by
  refine ⟨(1-B.q)*f 0+B.q*f B.b,0,B.b,Nat.zero_le _,le_rfl,B.q,⟨B.pos,B.atMostOne⟩,?_,rfl⟩
  simp [mul_comm]

theorem hull_bdd (B : Block) (f : ℕ → ℝ) :
    BddAbove {v : ℝ | ∃ a c : ℕ, a ≤ c ∧ c ≤ B.b ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1,
      (1-θ)*a+θ*c=B.b*B.q ∧ v=(1-θ)*f a+θ*f c} := by
  classical
  let C := ∑ i ∈ Finset.range (B.b+1), |f i|
  have bound (i : ℕ) (hi : i ≤ B.b) : f i ≤ C :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.mpr (by omega)))
  refine ⟨C,?_⟩
  rintro v ⟨a,c,hac,hc,θ,hθ,_,rfl⟩
  have h0 : 0 ≤ 1-θ := by linarith [hθ.2]
  have h1 := mul_le_mul_of_nonneg_left (bound a (hac.trans hc)) h0
  have h2 := mul_le_mul_of_nonneg_left (bound c hc) hθ.1
  nlinarith

theorem hull_chord_le (B : Block) (f : ℕ → ℝ) (a c : ℕ) (hac : a ≤ c) (hc : c ≤ B.b)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (mean : (1-θ)*a+θ*c=B.b*B.q) :
    (1-θ)*f a+θ*f c ≤ hull B f :=
  le_csSup (hull_bdd B f) ⟨a,c,hac,hc,θ,hθ,mean,rfl⟩

theorem hull_le (B : Block) (f : ℕ → ℝ) (C : ℝ)
    (bound : ∀ a c : ℕ, a ≤ c → c ≤ B.b → ∀ θ ∈ Set.Icc (0:ℝ) 1,
      (1-θ)*a+θ*c=B.b*B.q → (1-θ)*f a+θ*f c ≤ C) : hull B f ≤ C := by
  apply csSup_le (hull_nonempty B f)
  rintro v ⟨a,c,hac,hc,θ,hθ,mean,rfl⟩
  exact bound a c hac hc θ hθ mean

theorem hull_mono (B : Block) (f g : ℕ → ℝ) (h : ∀ i ≤ B.b, f i ≤ g i) : hull B f ≤ hull B g := by
  apply hull_le
  intro a c hac hc θ hθ mean
  calc
    _ ≤ (1-θ)*g a+θ*g c := add_le_add
      (mul_le_mul_of_nonneg_left (h a (hac.trans hc)) (by linarith [hθ.2]))
      (mul_le_mul_of_nonneg_left (h c hc) hθ.1)
    _ ≤ _ := hull_chord_le B g a c hac hc θ hθ mean

end DependentQuartets
