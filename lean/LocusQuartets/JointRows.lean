module

public import LocusQuartets.JointVote

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Root

def abstain (k : ℕ) : Menu k := Report.pure ⟨0,0,0⟩

theorem abstain_run (k : ℕ) (f : ℝ → ℝ) : (abstain k).run f = f 0 := by
  simp [abstain,Report.pure_run,Report.diff]

theorem abstain_cycle (k : ℕ) (f : ℝ → ℝ) : (abstain k).cycle f = f 0 := by
  simp [abstain,Menu.cycle,Report.pure,ite_mul,← Finset.sum_div]
  ring

/-- An admissible choice of continuation kernels for a witness to
simultaneous realizability. On every unexposed event all scores vanish. -/
def silent : Continuation :=
  ⟨abstain 0,abstain 1,abstain 1,abstain 1,abstain 1,abstain 1,
    abstain 2,abstain 2,abstain 2,abstain⟩

variable (p : Rates) (agg : Bool) (t : ℝ)

/-- Put all three resolutions on the same ancestral genealogy within
each class of quartets. This coupling is a witness for the projected
family laws. It makes no claim about the dependence of different
quartets in a biological family. -/
def vectors (category : Option Bool) : ℕ → (Vector → ℝ) → ℝ
  | 0, F =>
    let quiet (c y : ℝ) := guardClock c y (star F) (F (centered .xy))
    proposals (p.load t) 0 * match category with
      | none => guardClock p.clock (2*t^3) (quiet (2*p.coal) (p.first t)) (F 0)
      | some b => guardClock p.clock (p.upper t) (quiet (pairsIn b*p.coal) t) (F 0)
  | 1, F =>
    let birth (r : ℝ) (a : Bool) := guardClock p.clock (p.height t)
      (r*p.hit * solo agg a F + (1-r*p.hit) * F 0) (F 0)
    p.single t (p.early t) * (match category with
      | none => birth 2 true
      | some _ => F 0) +
    p.single t (p.middle t) * (match category with
      | none => guardClock p.clock (p.upper t) (F 0) (F 0)
      | some b => birth (pairsIn b) false) +
    p.single t (p.fringe t) * F 0
  | 2, F =>
    match category with
    | none =>
      p.both t * guardClock p.clock (p.height t)
        (p.bothOrders * sixPairs agg F + (1-6*p.bothOrders)*F 0)
        (F 0) + p.elsewhere t * F 0
    | some _ => proposals (p.load t) 2 * F 0
  | k+3, F => proposals (p.load t) (k+3) * F 0

theorem vectors_law (ht : 0 < t) (c : Option Bool) (k : ℕ) : Discrete (vectors p agg t c k) := by
  have z := Discrete.point (0 : Vector)
  have pr := proposals_nonneg (p.load_pos ht).le
  have h := p.coal_pos
  have cc := p.clock_pos.le
  have hh := (p.height_pos ht).le
  match k with
  | 0 =>
    have hs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
      star_law.guard (Discrete.point (centered .xy)) ha hb
    cases c with
    | none =>
      exact ((hs (by positivity : 0 ≤ 2*p.coal) (p.first_nonneg t)).guard z cc
        (by positivity : 0 ≤ 2*t^3)).scale (pr 0)
    | some b =>
      exact ((hs (mul_nonneg (pairsIn_bounds b).1.le h.le) ht.le).guard z cc
        (p.upper_nonneg ht)).scale (pr 0)
  | 1 =>
    have ha := p.single_nonneg t (show 0 ≤ p.early t from p.window_nonneg 0 (p.first_nonneg t))
    have hb := p.single_nonneg t (show 0 ≤ p.middle t from p.window_nonneg _ ht.le)
    have hc := p.single_nonneg t (show 0 ≤ p.fringe t from
      add_nonneg (p.window_nonneg _ (by positivity)) (p.window_nonneg _ (by positivity)))
    have hs (a : Bool) : Discrete (solo agg a) := ancestral_law _ _ _ _
    cases c with
    | none =>
      have hu := ((hs true).scale (show 0 ≤ 2*p.hit by linarith [p.hit_pos])).add
        (z.scale (show 0 ≤ 1-2*p.hit by linarith [p.hit_le]))
      exact (((hu.guard z cc hh).scale ha).add
        ((z.guard z cc (p.upper_nonneg ht)).scale hb)).add (z.scale hc)
    | some b =>
      have hu := ((hs false).scale (mul_nonneg (pairsIn_bounds b).1.le p.hit_pos.le)).add
        (z.scale (show 0 ≤ 1-pairsIn b*p.hit by
          linarith [mul_le_mul_of_nonneg_right (pairsIn_bounds b).2 p.hit_pos.le,p.hit_le]))
      exact ((z.scale ha).add ((hu.guard z cc hh).scale hb)).add (z.scale hc)
  | 2 =>
    cases c with
    | some _ => exact z.scale (pr _)
    | none =>
      have hi : 0 ≤ p.bothOrders := by rw [Rates.bothOrders_eq]; positivity
      have hj : 0 ≤ p.both t := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
      exact (((((sixPairs_law agg).scale hi).add
        (z.scale (sub_nonneg.mpr p.bothOrders_le))).guard z cc hh).scale hj).add
          (z.scale (p.elsewhere_nonneg ht))
  | k+3 => exact z.scale (pr _)

theorem trans_row {q : Profile} {i j : Split} (h : fits q i j = true) (k : ℕ) (f : ℝ → ℝ) :
    vectors p agg t none k (compare i j f) =
      p.stratum t agg (.transversal q (position i j)) silent f k := by
  have hn := fits_ne h
  match k with
  | 0 => simp only [vectors,star_compare hn,centered_compare hn,zero_compare,
      Rates.stratum,Rates.zeroRow,silent,abstain_run]
  | 1 => simp only [vectors,solo_compare _ _ hn,zero_compare,Rates.stratum,Rates.earlyRow,
      Rates.middleRow,silent,abstain_run,abstain_cycle]
  | 2 => simp only [vectors,sixPairs_compare _ h,zero_compare,Rates.stratum,Rates.doubleRow,
      silent,abstain_run,abstain_cycle]
  | k+3 => simp only [vectors,zero_compare,Rates.stratum,silent,abstain_run]

theorem sister_row (b : Bool) {j : Split} (hj : j ≠ .xy) (k : ℕ) (f : ℝ → ℝ) :
    vectors p agg t (some b) k (compare .xy j f) =
      p.stratum t agg (.sisters b) silent f k := by
  have hp : position .xy j = .xy := by simp [position]
  match k with
  | 0 => simp only [vectors,star_compare hj.symm,centered_compare hj.symm,zero_compare,
      hp,sign,Rates.stratum,Rates.zeroRow,silent,abstain_run]
  | 1 => simp only [vectors,solo_compare _ _ hj.symm,zero_compare,hp,Rates.stratum,Rates.earlyRow,
      Rates.middleRow,silent,abstain_run,abstain_cycle]
  | 2 => simp only [vectors,zero_compare,Rates.stratum,Rates.doubleRow,silent,abstain_run]
  | k+3 => simp only [vectors,zero_compare,Rates.stratum,silent,abstain_run]

theorem norm (c : Option Bool) (k : ℕ) :
    vectors p agg t c k 1 = proposals (p.load t) k := by
  cases c with
  | none =>
    exact (trans_row p agg t (q := ⟨true,false,true,false⟩) (i := .xy) (j := .xz)
      (by decide) k 1).trans (p.stratum_one agg _ silent t k)
  | some b =>
    exact (sister_row p agg t b (j := .xz) (by decide) k 1).trans (p.stratum_one agg _ silent t k)

end LocusQuartets.Coupling
