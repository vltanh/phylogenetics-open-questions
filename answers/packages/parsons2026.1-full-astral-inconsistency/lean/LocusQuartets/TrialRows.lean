module

public import LocusQuartets.TrialLaw
public import LocusQuartets.TrialWindow

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Root Rates
open scoped Classical

/-- A simultaneous example for the hypotheses on the projected
laws. Extra clock points leave the same conditional report in place.
A birth on the upper interval uses the common daughter distribution.
Two middle proposals use the distribution of the distinct pairs. -/
def common (p : Rates) (agg : Bool) (F : Vector → ℝ) :=
  2*p.hit * solo agg true F + (1-2*p.hit) * F 0

def blocks (p : Rates) (agg : Bool) (F : Vector → ℝ) :=
  p.bothOrders * sixPairs agg F + (1-6*p.bothOrders) * F 0

variable (p : Rates) (agg : Bool)

theorem common_law : Ballot 1 (common p agg) := by
  have h : Ballot 1 (solo agg true) := by
    refine ⟨ancestral_law _ _ _ _,?_,fun F hf => solo_support agg F hf true⟩
    exact shared_one agg true .xy
  exact h.mix (Ballot.empty 1) (by linarith [p.hit_pos]) (by linarith [p.hit_le])

theorem blocks_law : Ballot 2 (blocks p agg) := by
  have h : 0 ≤ p.bothOrders := by rw [bothOrders_eq]; positivity
  have hn : sixPairs agg 1 = 6 := by
    exact (sixPairs_compare agg (q := ⟨true,false,true,false⟩)
      (i := .xy) (j := .xz) (by decide) 1).trans (Profile.pair_one _ agg)
  refine ⟨((sixPairs_law agg).scale h).add
    ((Discrete.point (0 : Vector)).scale (sub_nonneg.mpr p.bothOrders_le)),?_,?_⟩
  · simp only [blocks,hn,Pi.one_apply]
    ring
  · intro F hf
    rw [blocks,pairs_support agg F hf,hf 0 (zero_counts 2),mul_zero,mul_zero,add_zero]

def centralTrial (t s : ℝ) : ℕ → (Vector → ℝ) → ℝ
  | 0, F => guardClock (2*p.coal) s (star F) (F (centered .xy))
  | 1, F => above p t s * common p agg F + (1-above p t s) * F 0
  | 2, F => inside p t s * blocks p agg F + (1-inside p t s) * F 0
  | _+3, F => F 0

variable {t s : ℝ}

theorem central_law (ht : 0 < t) (hs : 0 ≤ s) (k : ℕ) :
    Ballot k (centralTrial p agg t s k) := by
  match k with
  | 0 =>
    exact Ballot.uniform.guard (Ballot.pure (centered_counts .xy))
      (mul_nonneg (by norm_num) p.coal_pos.le) hs
  | 1 =>
    have he := above_bounds p ht hs
    exact (common_law p agg).mix (Ballot.empty _) he.1 he.2
  | 2 =>
    have he := inside_bounds p ht hs
    exact (blocks_law p agg).mix (Ballot.empty _) he.1 he.2
  | k+3 => exact Ballot.empty _

/-- A complete cherry has its own resolving population. -/
def sideTrial (p : Rates) (t : ℝ) : ℕ → (Vector → ℝ) → ℝ
  | 0, F => guardClock p.coal t (star F) (F (centered .xy))
  | _+1, F => F 0

theorem side_law (ht : 0 < t) (k : ℕ) : Ballot k (sideTrial p t k) := by
  match k with
  | 0 => exact Ballot.uniform.guard (Ballot.pure (centered_counts .xy)) p.coal_pos.le ht.le
  | k+1 => exact Ballot.empty _

/-- Encode a projection to the true split versus resolution j. -/
def projected (j : Split) : Curve :=
  fun t s k => if h : 0 < t ∧ 0 ≤ s
    then Classical.choose ((central_law p agg h.1 h.2 k).report .xy j) else abstain k

theorem projected_run (j : Split) (ht : 0 < t) (hs : 0 ≤ s) (k : ℕ) (f : ℝ → ℝ) :
    (projected p agg j t s k).run f = centralTrial p agg t s k (compare .xy j f) := by
  rw [projected,dite_eq_left (And.intro ht hs)]
  exact Classical.choose_spec ((central_law p agg ht hs k).report .xy j) f

theorem common_compare {j : Split} (hj : j ≠ .xy) (f : ℝ → ℝ) :
    common p agg (compare .xy j f) =
      2*p.hit * shared agg true .xy f + (1-2*p.hit)*f 0 := by
  rw [common,solo_compare _ _ hj.symm,zero_compare]
  rfl

theorem grouped_compare (f : ℝ → ℝ) :
    blocks p agg (compare .xy .xz f) =
      p.bothOrders * (Profile.mk true false true false).pairSum agg f +
      (1-6*p.bothOrders) * f 0 := by
  rw [blocks,sixPairs_compare agg (q := ⟨true,false,true,false⟩) (by decide),zero_compare]

theorem other_symmetric (f : ℝ → ℝ) :
    blocks p agg (compare .xy .xw f) = blocks p agg (compare .xy .xw (fun x => f (-x))) := by
  have he : compare .xy .xw (fun x => f (-x)) = compare .xw .xy f := by
    funext x
    simp only [compare,neg_sub]
  rw [he,blocks,blocks,zero_compare,zero_compare,
    sixPairs_compare agg (i := .xy) (j := .xw) (q := ⟨true,false,false,true⟩) (by decide),
    sixPairs_compare agg (i := .xw) (j := .xy) (q := ⟨true,false,false,true⟩) (by decide)]

end LocusQuartets.Coupling
