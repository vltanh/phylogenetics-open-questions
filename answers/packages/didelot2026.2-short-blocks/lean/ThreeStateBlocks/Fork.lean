module

public import ThreeStateBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

/-- `thm:stationary` The proposed transition rows and their lumped masses. -/
theorem forkRows (a b w : K) :
    unitRows (fork a b w) ∧
    ∀ i u, (∑ j : Fin 3, if lump j = u then fork a b w i j else 0) =
      binary a b (lump i) u := by
  constructor
  · intro i
    fin_cases i <;> simp [fork, Fin.sum_univ_succ]
    ring
  · intro i u
    fin_cases i <;> fin_cases u <;> norm_num [lump, fork, binary, Fin.sum_univ_succ]
    ring

/-- `thm:stationary` The two nonconstant eigenvalues give the transition determinant. -/
theorem forkDet (z : Params K) :
    z.P.det = z.alpha * z.beta := by
  simp [Matrix.det_fin_three, Params.P, fork, Params.alpha, Params.beta]
  ring

/-- `thm:projection` Equal satellite emissions project the forward likelihood for every initial row. -/
theorem projectWord (a b w p0 pI : K) (x : Vec K 3) (ys : List Bool) :
    prob x (fork a b w) ![p0,pI,pI] ys =
      prob (grouped x) (binary a b) ![p0,pI] ys := by
  have commute (q : Vec K 3) (y : Bool) :
      grouped (advance (fork a b w) ![p0,pI,pI] q y) =
        advance (binary a b) ![p0,pI] (grouped q) y := by
    funext i
    cases y <;> fin_cases i <;> simp [grouped, advance, density, fork, binary, Fin.sum_univ_succ] <;> ring
  have words (q : Vec K 3) : grouped (ys.foldl (advance (fork a b w) ![p0,pI,pI]) q) =
      ys.foldl (advance (binary a b) ![p0,pI]) (grouped q) := by
    induction ys generalizing q with
    | nil => rfl
    | cons y tail ih => simp only [List.foldl_cons, ih, commute]
  unfold prob
  rw [← words]
  simp [Fin.sum_univ_succ, grouped]

/-- `thm:projection` Exact stationary likelihood collapse for equal satellite emissions. -/
theorem equalEmissions (a b w p0 pI : K) (ys : List Bool) :
    prob (start a b w) (fork a b w) ![p0,pI,pI] ys =
      prob (startTwo a b) (binary a b) ![p0,pI] ys := by
  have he : grouped (start a b w) = startTwo a b := by
    funext i
    fin_cases i <;> simp [grouped, start, startTwo]
    ring
  rw [projectWord, he]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `thm:stationary` The interior chain is stochastic with a positive reversible stationary law. -/
theorem stationaryFork (a b w : K)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1) :
    stochastic (fork a b w) ∧ positiveLaw (start a b w) (fork a b w) ∧
      balanced (start a b w) (fork a b w) := by
  have hs : 0 < a+b := add_pos ha.1 hb.1
  have hw' := sub_pos.mpr hw.2
  have ha' := sub_pos.mpr ha.2
  have hb' := sub_pos.mpr hb.2
  have ha0 := ha.1
  have hb0 := hb.1
  have hw0 := hw.1
  refine ⟨⟨?_, (forkRows a b w).1⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [fork] <;> first | positivity | linarith
  · intro i
    fin_cases i <;> simp [start] <;> positivity
  · simp [start, Fin.sum_univ_succ]
    field_simp
    ring
  · intro j
    fin_cases j <;> simp [fork, start, Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [fork, start] <;> ring

lemma positive_r (z : Params K) (h : z.interior) : 0 < z.r :=
  div_pos h.2.2.1 (add_pos h.1 h.2.2.1)

lemma positive_s (z : Params K) (h : z.interior) : 0 < z.s := by
  unfold Params.s Params.r
  exact sub_pos.mpr ((div_lt_one (add_pos h.1 h.2.2.1)).mpr (lt_add_of_pos_left _ h.1))

lemma positive_beta (z : Params K) (h : z.interior) : 0 < z.beta :=
  sub_pos.mpr h.2.2.2.1

lemma sorted_modes (z : Params K) (h : z.interior) : z.alpha < z.beta := by
  unfold Params.alpha Params.beta
  linarith [h.1]

lemma positive_v (z : Params K) (h : z.separated) : 0 < z.v :=
  mul_pos (mul_pos h.1.2.2.2.2.1 (sub_pos.mpr h.1.2.2.2.2.2))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.2.ne))

lemma positive_B (z : Params K) (h : z.separated) : 0 < z.B :=
  mul_pos (positive_s z h.1) (positive_v z h)

lemma activePositive (z : Params K) (h : z.active) : 0 < z.B :=
  mul_pos (positive_s z h.1) (mul_pos (mul_pos h.1.2.2.2.2.1 (sub_pos.mpr h.1.2.2.2.2.2))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.ne)))

omit [IsStrictOrderedRing K] in
lemma sepActive {z : Params K} (hz : z.separated) : z.active := ⟨hz.1,hz.2.2⟩

end ThreeStateBlocks
