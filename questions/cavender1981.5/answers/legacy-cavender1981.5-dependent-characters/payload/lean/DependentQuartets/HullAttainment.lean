module
public import DependentQuartets.HullBasics
@[expose] public noncomputable section
namespace DependentQuartets

noncomputable def chordValue (μ : ℝ) (f : ℕ → ℝ) (a c : ℕ) : ℝ :=
  if a = c then f a else f a + (μ-a)/(c-a)*(f c-f a)

theorem chord_value (B : Block) (f : ℕ → ℝ) (a c : ℕ) (hac : a ≤ c)
    (θ : ℝ) (mean : (1-θ)*a+θ*c=B.b*B.q) :
    (1-θ)*f a+θ*f c = chordValue (B.b*B.q) f a c := by
  unfold chordValue
  split_ifs with equal
  · subst c; ring
  · have ne : (c:ℝ)-(a:ℝ) ≠ 0 := by exact_mod_cast (show (c:ℤ)-(a:ℤ) ≠ 0 by omega)
    rw [← mean]
    field_simp
    ring

theorem hull_attained (B : Block) (f : ℕ → ℝ) :
    ∃ a c : ℕ, a ≤ c ∧ c ≤ B.b ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1,
      (1-θ)*a+θ*c=B.b*B.q ∧ hull B f=(1-θ)*f a+θ*f c := by
  let S := {v : ℝ | ∃ a c : ℕ, a ≤ c ∧ c ≤ B.b ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1,
      (1-θ)*a+θ*c=B.b*B.q ∧ v=(1-θ)*f a+θ*f c}
  have finite : S.Finite := by
    apply (Set.finite_range (fun z : Fin (B.b+1) × Fin (B.b+1) =>
      chordValue (B.b*B.q) f z.1 z.2)).subset
    rintro v ⟨a,c,hac,hc,θ,hθ,mean,rfl⟩
    refine ⟨(⟨a,by omega⟩,⟨c,by omega⟩),?_⟩
    exact (chord_value B f a c hac θ mean).symm
  exact (hull_nonempty B f).csSup_mem finite

theorem hull_le_last (B : Block) (f : ℕ → ℝ) (mono : Monotone f) : hull B f ≤ f B.b := by
  apply hull_le
  intro a c hac hc θ hθ mean
  have h1 := mul_le_mul_of_nonneg_left (mono (hac.trans hc)) (show 0 ≤ 1-θ by linarith [hθ.2])
  have h2 := mul_le_mul_of_nonneg_left (mono hc) hθ.1
  nlinarith

theorem hull_point_le (B : Block) (f : ℕ → ℝ) (d : ℕ) (hd : d ≤ B.b)
    (mean : (d:ℝ)=B.b*B.q) : f d ≤ hull B f := by
  have h := hull_chord_le B f d d le_rfl hd 0 (by norm_num) (by simpa using mean)
  simpa using h

theorem hull_cross_le (B : Block) (f : ℕ → ℝ) (a c : ℕ) (hac : a < c) (hc : c ≤ B.b)
    (haμ : (a:ℝ) ≤ B.b*B.q) (hμc : B.b*B.q ≤ c) :
    ((c:ℝ)-B.b*B.q)*f a+(B.b*B.q-a)*f c ≤ ((c:ℝ)-a)*hull B f := by
  have den : 0 < (c:ℝ)-(a:ℝ) := by exact_mod_cast (show (0:ℤ)<(c:ℤ)-a by omega)
  let θ := (B.b*B.q-a)/((c:ℝ)-a)
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) den.le,(div_le_one den).2 (by linarith)⟩
  have h := hull_chord_le B f a c hac.le hc θ hθ (by dsimp [θ]; field_simp; ring)
  have eq : (1-θ)*f a+θ*f c =
      (((c:ℝ)-B.b*B.q)*f a+(B.b*B.q-a)*f c)/((c:ℝ)-a) := by
    dsimp [θ]; field_simp; ring
  rw [eq] at h
  have := (div_le_iff₀ den).mp h
  simpa [mul_comm] using this

end DependentQuartets
