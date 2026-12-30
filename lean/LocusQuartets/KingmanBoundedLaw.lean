module

public import LocusQuartets.KingmanBoundedPayoff

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)
open MeasureTheory

variable (N : Capacity) {u : Split} {V : Value}

theorem right_valid (hu : u ≠ .xy) (r : Limb) (h : Valid V) : Valid (right N u r V) := by
  have hv (n : ℕ) := (h.addLineages n).trace N (early_unit hu) r.path
  exact ⟨fun n => (hv n).full r.initial,fun n => (hv n).nonneg r.initial,
    fun n => (hv n).le r.initial⟩

theorem gap_le_one (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V) : gap N u l r V ≤ 1 := by
  rw [gap,div_le_iff₀ (limbs_positive N u l r h),one_mul]
  exact ((right_valid N hu r h.valid).trace N (early_unit hu) l.path).le _

variable (E : Numbering) (d : Horizon) (s : Schedule)

/-- Evaluate a test of the realized split contrast at the first marked
merger, continuing to sample neutral pairs until the deadline. -/
def testExperiment (u : Split) (f : ℝ → ℝ) : Value :=
  let N := s.capacity
  slotTrace E (payoff (m := 2) f u) N s.left.path
    (testRight E N f u s.right (testCrown E N f u d s.above))

def conditional (u : Split) (f : ℝ → ℝ) :=
  (testExperiment E d s u f).score s.left.initial / mass E d s

theorem testExperiment_agrees (hu : u ≠ .xy) (f : ℝ → ℝ) :
    Agrees True 2 s.left.initial (testExperiment E d s u f) (transform f
      (limbs s.capacity u s.left s.right (crown s.capacity u d s.above))) := by
  have hN : s.left.bound + s.right.bound + s.above.incoming ≤ s.capacity.val := le_rfl
  have h := testCrown_agrees E s.capacity f hu d s.above hN
  have hv := (crown_symmetric s.capacity u d s.above).valid
  have hr := testRight_agrees E s.capacity f s hu hv (by omega) h
  exact slotTrace_test E s.capacity f (early_unit hu) (transforms_early f hu)
    s.left.path (by decide) (by change s.left.bound ≤ s.capacity.val; omega)
    (right_valid s.capacity hu s.right hv) hr

theorem joint_law (hu : u ≠ .xy) (f : ℝ → ℝ) :
    (testExperiment E d s u f).score s.left.initial =
      weighted E d s u * f 1 + (mass E d s - weighted E d s u) * fair f := by
  rw [(testExperiment_agrees E d s hu f).score trivial _ s.pair le_rfl,
    weighted_eq,mass_eq E d s u,transform]
  ring

/-- The law given complete coalescence is a mixture of a forced true
split and a uniform split. This identity holds for every test function. -/
theorem conditional_law (hu : u ≠ .xy) (f : ℝ → ℝ) :
    conditional E d s u f =
      signal E d s u * f 1 + (1 - signal E d s u) * fair f := by
  rw [conditional,joint_law E d s hu, signal]
  have h := (mass_pos E d s).ne'
  field_simp

theorem signal_gap (u : Split) :
    signal E d s u = gap s.capacity u s.left s.right (crown s.capacity u d s.above) := by
  rw [signal,weighted_eq,mass_eq E d s u,gap]

/-- A fixed contribution outside the daughter adds to each of the three
possible contrasts. -/
theorem shifted_law (hu : u ≠ .xy) (z : ℝ) (f : ℝ → ℝ) :
    let q := gap s.capacity u s.left s.right (crown s.capacity u d s.above)
    conditional E d s u (fun x => f (z+x)) =
      q * f (z+1) + (1-q) * fair (fun x => f (z+x)) := by
  rw [conditional_law E d s hu,signal_gap]

/-- The same mixture identity holds when the neutral arrival counts,
population path and horizon are random before conditioning. -/
theorem mixture_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (labels : Ω → Numbering) (horizon : Ω → Horizon) (path : Ω → Schedule)
    (hm : AEStronglyMeasurable (fun ω => mass (labels ω) (horizon ω) (path ω)) μ)
    (hw : AEStronglyMeasurable (fun ω => weighted (labels ω) (horizon ω) (path ω) u) μ)
    (hu : u ≠ .xy) (f : ℝ → ℝ) :
    (∫ ω, (testExperiment (labels ω) (horizon ω) (path ω) u f).score (path ω).left.initial ∂μ) /
        (∫ ω, mass (labels ω) (horizon ω) (path ω) ∂μ) =
      mixture μ labels horizon path u * f 1 + (1-mixture μ labels horizon path u) * fair f := by
  have h₁ := mass_integrable μ labels horizon path hm
  have h₂ := weighted_integrable μ labels horizon path hw hu
  simp only [joint_law _ _ _ hu,mixture]
  have h₃ : Integrable (fun ω => mass (labels ω) (horizon ω) (path ω) -
      weighted (labels ω) (horizon ω) (path ω) u) μ := h₁.sub h₂
  rw [integral_add (h₂.mul_const _) (h₃.mul_const _),
    integral_mul_const,integral_mul_const,integral_sub h₁ h₂]
  have h := (total_mass_pos μ labels horizon path hm).ne'
  field_simp

end LocusQuartets.Kingman.Bounded
