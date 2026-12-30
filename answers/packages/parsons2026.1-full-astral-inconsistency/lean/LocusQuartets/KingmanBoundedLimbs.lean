module

public import LocusQuartets.KingmanBoundedPath

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)

/-- A population immediately after the first meeting of at least three
marks. Conditional on reaching this point without a marked merger,
symmetry gives zero expected contrast, even with the completion test. -/
structure Symmetric (V : Value) : Prop where
  fair : V.score = 0
  prob : Probability V.full
  decreasing : Antitone V.full
  positive : ∀ n, 0 < V.full n

/-- Each side contributes its initial count and its path before the first
population containing three or more marks. A lone mark has empty path. -/
structure Limb where
  initial : ℕ
  path : Path

variable {V : Value} {u : Split} (N : Capacity)

/-- First hold the number of lineages from the left side fixed, and average
over the independent coalescent in the right side. -/
def right (u : Split) (r : Limb) (V : Value) : Value where
  full n := (trace N (reward (m := 2) u) r.path (addLineages n V)).full r.initial
  score n := (trace N (reward (m := 2) u) r.path (addLineages n V)).score r.initial

theorem right_full (u : Split) (r : Limb) (V : Value) (n : ℕ) :
    (right N u r V).full n = through N r.path (fun k => V.full (k+n)) r.initial := by
  simp only [right,trace_full,addLineages]

theorem right_residual (hu : u ≠ .xy) (r : Limb) (h : Symmetric V) (n : ℕ) :
    (right N u r V).residual n = clean N r.path (fun k => V.full (k+n)) r.initial := by
  have hp : Probability (addLineages n V).full := fun k => h.prob (k+n)
  have he : (addLineages n V).residual = fun k => V.full (k+n) := by
    funext k
    simp [Value.residual,addLineages,h.fair]
  have hr : Probability (addLineages n V).residual := by rw [he]; exact hp
  change (trace N (reward (m := 2) u) r.path (addLineages n V)).residual r.initial = _
  rw [trace_early N (early_mean hu) _ _ hp hr,he]

theorem right_prob (u : Split) (r : Limb) (h : Symmetric V) :
    Probability (right N u r V).full := by
  intro n
  rw [right_full]
  exact through_prob N r.path (fun k => h.prob (k+n)) _

theorem right_pos (u : Split) (r : Limb) (h : Symmetric V) (n : ℕ) :
    0 < (right N u r V).full n := by
  rw [right_full]
  exact through_pos N r.path (fun k => h.prob (k+n)) (fun k => h.positive _) _

theorem right_residual_prob (hu : u ≠ .xy) (r : Limb) (h : Symmetric V) :
    Probability (right N u r V).residual := by
  intro n
  rw [right_residual N hu r h]
  exact clean_prob N r.path (fun k => h.prob (k+n)) _

theorem right_antitone (u : Split) (r : Limb) (h : Symmetric V) :
    Antitone (right N u r V).full := by
  intro a b hab
  rw [right_full,right_full]
  exact through_mono N r.path (fun k => h.prob (k+b)) (fun k => h.prob (k+a))
    (fun k => h.decreasing (Nat.add_le_add_left hab k)) _

theorem right_compare (hu : u ≠ .xy) (r : Limb) (h : Symmetric V) (n : ℕ) :
    (right N u r V).residual n ≤ Real.exp (-length r.path) * (right N u r V).full n := by
  rw [right_residual N hu r h, right_full]
  simpa only [mul_one] using clean_compare N r.path (fun k => h.prob (k+n))
    (fun k => h.prob (k+n)) (fun _ _ he => h.decreasing (Nat.add_le_add_right he n))
    zero_le_one (fun k => (one_mul _).ge) r.initial

/-- The outcome at the bottom of the two populations. A merger in either
population determines the true split. The full test still includes every
lineage from both populations. -/
def limbs (u : Split) (l r : Limb) (V : Value) : Value :=
  trace N (reward (m := 2) u) l.path (right N u r V)

def gap (u : Split) (l r : Limb) (V : Value) : ℝ :=
  (limbs N u l r V).score l.initial / (limbs N u l r V).full l.initial

def distance (l r : Limb) := length l.path + length r.path

theorem distance_nonneg (l r : Limb) : 0 ≤ distance l r :=
  add_nonneg (length_nonneg _) (length_nonneg _)

theorem limbs_positive (u : Split) (l r : Limb) (h : Symmetric V) :
    0 < (limbs N u l r V).full l.initial := by
  rw [limbs,trace_full]
  exact through_pos N _ (right_prob N u r h) (right_pos N u r h) _

theorem limbs_compare (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V) :
    (limbs N u l r V).residual l.initial ≤
      Real.exp (-distance l r) * (limbs N u l r V).full l.initial := by
  have h₁ := right_prob N u r h
  have h₂ := right_residual_prob N hu r h
  rw [limbs,trace_full,trace_early N (early_mean hu) l.path _ h₁ h₂,
    distance,neg_add,Real.exp_add]
  exact clean_compare N _ h₁ h₂ (right_antitone N u r h)
    (Real.exp_nonneg _) (right_compare N hu r h) _

theorem gap_bound (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V) :
    1 - Real.exp (-distance l r) ≤ gap N u l r V := by
  rw [gap,le_div_iff₀ (limbs_positive N u l r h)]
  have he := limbs_compare N hu l r h
  rw [Value.residual, Pi.sub_apply] at he
  linarith

theorem gap_nonneg (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V) :
    0 ≤ gap N u l r V :=
  le_trans (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (distance_nonneg l r))))
    (gap_bound N hu l r h)

theorem gap_pos (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V) (hd : 0 < distance l r) :
    0 < gap N u l r V :=
  lt_of_lt_of_le (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))) (gap_bound N hu l r h)

/-- Without a deadline the continuation accepts every final count. -/
theorem gap_exact (hu : u ≠ .xy) (l r : Limb) (h : Symmetric V)
    (hc : V.full = fun _ => 1) :
    gap N u l r V = 1 - Real.exp (-distance l r) := by
  have hf : (right N u r V).full = fun _ => 1 := by
    funext n
    rw [right_full,hc,through_const]
  have hr : (right N u r V).residual = fun _ => Real.exp (-length r.path)*1 := by
    funext n
    rw [right_residual N hu r h,hc,clean_const]
  have hfull : (limbs N u l r V).full = fun _ => 1 := by
    rw [limbs,trace_full,hf,through_const]
  have he : (limbs N u l r V).residual l.initial = Real.exp (-distance l r) := by
    rw [limbs,trace_early N (early_mean hu) l.path _ (right_prob N u _ h)
      (right_residual_prob N hu _ h), hr, clean_const,distance,neg_add,Real.exp_add,mul_one]
  rw [Value.residual, Pi.sub_apply,hfull] at he
  rw [gap,hfull,div_one]
  linarith

end LocusQuartets.Kingman.Bounded
