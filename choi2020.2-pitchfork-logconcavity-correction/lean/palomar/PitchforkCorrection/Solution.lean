import PitchforkCorrection.Main

namespace PitchforkCorrectionChallenge

abbrev Vertex := Fin 10
abbrev Edge := Vertex × Vertex
abbrev Graph := Finset Edge

def adjacent (g : Graph) (u v : Vertex) : Prop := (u, v) ∈ g ∨ (v, u) ∈ g

instance (g : Graph) (u v : Vertex) : Decidable (adjacent g u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ g ∨ (v, u) ∈ g))

/-- Leaves adjacent to a vertex in the concrete six-taxon graph. -/
def leafNeighbors (g : Graph) (v : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun w => w.val < 6 ∧ adjacent g v w)

/-- A pitchfork consists of an adjacent cherry vertex (two leaf neighbours)
and its parent vertex (one leaf neighbour). In a binary unrooted tree with
at least six leaves this is exactly a three-leaf component of an edge cut. -/
def pitchforkCount (g : Graph) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun uv : Vertex × Vertex =>
    adjacent g uv.1 uv.2 ∧ (leafNeighbors g uv.1).card = 2 ∧
      (leafNeighbors g uv.2).card = 1)).card

def edge : Fin 7 → Edge := ![(2, 7), (0, 6), (1, 6), (3, 8), (4, 8), (6, 7), (7, 8)]

def fiveTree : Graph := {(2, 7), (0, 6), (1, 6), (3, 8), (4, 8), (6, 7), (7, 8)}

def grow (i : Fin 7) : Graph :=
  (fiveTree.erase (edge i)) ∪ {((edge i).1, 9), ((edge i).2, 9), (5, 9)}

/-- The first five edges are pendant; all seven edges are allowed for PDA. -/
def yhkChoices : Finset (Fin 7) := {0, 1, 2, 3, 4}
def pdaChoices : Finset (Fin 7) := Finset.univ

noncomputable def growthLaw (choices : Finset (Fin 7)) (k : ℕ) : ℝ :=
  ((choices.filter (fun i => pitchforkCount (grow i) = k)).card : ℝ) /
    (choices.card : ℝ)

noncomputable def yhkLaw : ℕ → ℝ := growthLaw yhkChoices
noncomputable def pdaLaw : ℕ → ℝ := growthLaw pdaChoices

def twoPoint (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then r else if k = 2 then 1 - r else 0

def LogConcave (p : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, p k * p (k + 2) ≤ p (k + 1) ^ 2

noncomputable def mixtureLaw (a : ℝ) (k : ℕ) : ℝ := a * yhkLaw k + (1 - a) * pdaLaw k


theorem seven_edge_counts (i : Fin 7) :
    pitchforkCount (grow i) = if i = 0 then 0 else 2 := by
  exact PitchforkCorrection.seven_edge_counts i

theorem yhk_six_law (k : ℕ) : yhkLaw k = twoPoint (1 / 5) k := by
  exact PitchforkCorrection.yhk_six_law k

theorem pda_six_law (k : ℕ) : pdaLaw k = twoPoint (1 / 7) k := by
  exact PitchforkCorrection.pda_six_law k

theorem two_point_not_logconcave (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬LogConcave (twoPoint r) := by
  exact PitchforkCorrection.two_point_not_logconcave r hr0 hr1

theorem yhk_not_logconcave : ¬LogConcave yhkLaw := by
  exact PitchforkCorrection.yhk_not_logconcave 

theorem pda_not_logconcave : ¬LogConcave pdaLaw := by
  exact PitchforkCorrection.pda_not_logconcave 

theorem exact_defects :
    yhkLaw 0 * yhkLaw 2 - yhkLaw 1 ^ 2 = 4 / 25 ∧
    pdaLaw 0 * pdaLaw 2 - pdaLaw 1 ^ 2 = 6 / 49 := by
  exact PitchforkCorrection.exact_defects 

theorem mixture_not_logconcave (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ¬LogConcave (mixtureLaw a) := by
  exact PitchforkCorrection.mixture_not_logconcave a ha0 ha1

end PitchforkCorrectionChallenge
