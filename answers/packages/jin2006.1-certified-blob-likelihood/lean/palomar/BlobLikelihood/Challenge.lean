import Mathlib

namespace BlobLikelihoodChallenge

open scoped BigOperators

abbrev State := Fin 4
abbrev Message := State → ℝ

noncomputable def finiteMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

noncomputable def envelope {ι α : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → α → ℝ) (a : α) : ℝ := finiteMax (fun i => g i a)

def contextScore {α : Type*} [Fintype α] (c f : α → ℝ) : ℝ :=
  ∑ a, c a * f a

noncomputable def exactScore {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] (c : α → ℝ) (g : ι → α → ℝ) : ℝ :=
  finiteMax (fun i => contextScore c (g i))

noncomputable def relaxedScore {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] (c : α → ℝ) (g : ι → α → ℝ) : ℝ :=
  contextScore c (envelope g)

/-- Jukes--Cantor transition with total substitution probability 3/8. -/
noncomputable def K (a b : State) : ℝ := if a = b then 5 / 8 else 1 / 8

/-- Instantaneous transfer, exactly as in the source model. -/
def identityChannel (a b : State) : ℝ := if a = b then 1 else 0

/-- `false` selects the vertical edge y -> h; `true` selects x -> h. -/
noncomputable def inheritance (s : Bool) : ℝ := if s then 14 / 39 else 25 / 39

/--
Actual ancestral-state sum on the three-leaf gall. Its arcs are
v->x, v->y, x->A, y->B, y->h, x->h, h->C. Observations are A=C=0, B=1.
All ordinary arcs use K. The transfer x->h uses identityChannel.
-/
noncomputable def gall (s : Bool) (v : State) : ℝ :=
  ∑ x : State, ∑ y : State, ∑ h : State,
    K v x * K v y * K x 0 * K y 1 *
      (if s then identityChannel x h else K y h) * K h 0

noncomputable def weightedGall (s : Bool) (v : State) : ℝ := inheritance s * gall s v

noncomputable def stem (f : Message) (a : State) : ℝ := ∑ b, K a b * f b

noncomputable def mean (f : Message) : ℝ := (∑ a, f a) / 4

noncomputable def localUpper (v : State) : ℝ := max (weightedGall false v) (weightedGall true v)

/-- Exact uniform multiplicative gap after one ordinary incoming edge. -/
noncomputable def amplification : ℝ := 8295 / 8176

/-- A full binary scaffold. Each bud is replaced by one copy of the gall. -/
inductive Scaffold where
  | bud : Scaffold
  | fork (left right : Scaffold) : Scaffold
  deriving DecidableEq, Repr

def Scaffold.buds : Scaffold → ℕ
  | .bud => 1
  | .fork l r => l.buds + r.buds

/-- A single fixed switching in every gall. -/
def Plan : Scaffold → Type
  | .bud => Bool
  | .fork l r => Plan l × Plan r

def defaultPlan : (t : Scaffold) → Plan t
  | .bud => false
  | .fork l r => (defaultPlan l, defaultPlan r)

instance planNonempty (t : Scaffold) : Nonempty (Plan t) := ⟨defaultPlan t⟩

instance planFintype : (t : Scaffold) → Fintype (Plan t)
  | .bud => inferInstanceAs (Fintype Bool)
  | .fork l r =>
      letI := planFintype l
      letI := planFintype r
      inferInstanceAs (Fintype (Plan l × Plan r))

/--
Message across an incoming ordinary edge. At the root this edge is virtual:
the uniform root distribution makes its removal leave `mean` unchanged.
-/
noncomputable def eval : (t : Scaffold) → Plan t → Message
  | .bud, s => stem (weightedGall s)
  | .fork l r, s => stem (fun a => eval l s.1 a * eval r s.2 a)

noncomputable def upper : Scaffold → Message
  | .bud => stem localUpper
  | .fork l r => stem (fun a => upper l a * upper r a)

noncomputable def best (t : Scaffold) : ℝ := finiteMax (fun s : Plan t => mean (eval t s))

/-- A scaffold with n+1 buds; for n>=1 its physical root is binary. -/
def comb : ℕ → Scaffold
  | 0 => .bud
  | n + 1 => .fork .bud (comb n)

/-- Feasible message table: choices are retained until after marginalization. -/
noncomputable def frontier : Scaffold → Finset Message
  | .bud => by
      classical
      exact {stem (weightedGall false), stem (weightedGall true)}
  | .fork l r => by
      classical
      exact ((frontier l).product (frontier r)).image
        (fun fg => stem (fun a => fg.1 a * fg.2 a))


/- BEGIN TARGET envelope_bound -/
theorem envelope_bound {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g ≤ relaxedScore c g := by
  sorry
/- END TARGET -/

/- BEGIN TARGET envelope_exact_iff -/
theorem envelope_exact_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g = relaxedScore c g ↔
      ∃ i, ∀ a, 0 < c a → g i a = envelope g a := by
  sorry
/- END TARGET -/

/- BEGIN TARGET universal_collapse_iff -/
theorem universal_collapse_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (g : ι → α → ℝ) :
    (∀ c : α → ℝ, (∀ a, 0 ≤ c a) → exactScore c g = relaxedScore c g) ↔
      ∃ i, ∀ a, g i a = envelope g a := by
  sorry
/- END TARGET -/

/- BEGIN TARGET dominance_safe -/
theorem dominance_safe {α : Type*} [Fintype α] (c f g : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hfg : ∀ a, f a ≤ g a) :
    contextScore c f ≤ contextScore c g := by
  sorry
/- END TARGET -/

/- BEGIN TARGET jc_gall_values -/
theorem jc_gall_values :
    (∀ a : State, weightedGall false a = ![1225, 825, 375, 375] a / 79872) ∧
    (∀ a : State, weightedGall true a = ![1344, 784, 336, 336] a / 79872) := by
  sorry
/- END TARGET -/

/- BEGIN TARGET jc_gall_gap -/
theorem jc_gall_gap :
    mean (weightedGall false) = 175 / 19968 ∧
    mean (weightedGall true) = 175 / 19968 ∧
    mean localUpper = 973 / 106496 ∧
    mean localUpper = (417 / 400) * mean (weightedGall false) := by
  sorry
/- END TARGET -/

/- BEGIN TARGET mean_stem -/
theorem mean_stem (f : Message) : mean (stem f) = mean f := by
  sorry
/- END TARGET -/

/- BEGIN TARGET jc_stem_factor -/
theorem jc_stem_factor :
    1 < amplification ∧
    (∀ s : Bool, ∀ a : State,
      amplification * stem (weightedGall s) a ≤ stem localUpper a) ∧
    amplification * stem (weightedGall true) 0 = stem localUpper 0 := by
  sorry
/- END TARGET -/

/- BEGIN TARGET scaffold_amplification -/
theorem scaffold_amplification (t : Scaffold) :
    (∀ s : Plan t, ∀ a : State,
      amplification ^ t.buds * eval t s a ≤ upper t a) ∧
    amplification ^ t.buds * best t ≤ mean (upper t) := by
  sorry
/- END TARGET -/

/- BEGIN TARGET scaffold_ratio -/
theorem scaffold_ratio (t : Scaffold) :
    0 < best t ∧ amplification ^ t.buds ≤ mean (upper t) / best t := by
  sorry
/- END TARGET -/

/- BEGIN TARGET arbitrary_size -/
theorem arbitrary_size (n : ℕ) :
    (comb n).buds = n + 1 ∧
    amplification ^ (n + 1) * best (comb n) ≤ mean (upper (comb n)) := by
  sorry
/- END TARGET -/

/- BEGIN TARGET frontier_exact -/
theorem frontier_exact (t : Scaffold) (f : Message) :
    f ∈ frontier t ↔ ∃ s : Plan t, eval t s = f := by
  sorry
/- END TARGET -/

/- BEGIN TARGET frontier_best -/
theorem frontier_best (t : Scaffold) (h : (frontier t).Nonempty) :
    (frontier t).sup' h mean = best t := by
  sorry
/- END TARGET -/

end BlobLikelihoodChallenge
