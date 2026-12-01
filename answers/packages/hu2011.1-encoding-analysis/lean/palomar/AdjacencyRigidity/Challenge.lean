import Mathlib

-- BEGIN SHARED DEFINITIONS
/-! Concrete genomes, DCJ moves, and the generator criterion for adjacency marginals.
No continuous-time probability theory is assumed in these definitions. -/

namespace AdjacencyRigidity

structure Matching (α : Type*) where
  mate : α → α
  involutive : Function.Involutive mate
  noFixed : ∀ x, mate x ≠ x

@[ext] theorem Matching.ext {α : Type*} {M N : Matching α}
    (h : ∀ x, M.mate x = N.mate x) : M = N := by
  cases M with
  | mk m hm hn =>
    cases N with
    | mk n kn kl =>
      have : m = n := funext h
      subst n
      rfl

instance {α : Type*} [Finite α] : Finite (Matching α) :=
  Finite.of_injective Matching.mate (fun _ _ h => Matching.ext (congrFun h))

noncomputable instance {α : Type*} [Fintype α] : Fintype (Matching α) :=
  Fintype.ofFinite _

variable {α : Type*} [DecidableEq α]

/-- Force the adjacency `a b` by exchanging `b` and the old mate of `a`.
If the adjacency is already present, this does nothing. -/
def force (M : Matching α) (a b : α) : Matching α where
  mate x := Equiv.swap (M.mate a) b (M.mate (Equiv.swap (M.mate a) b x))
  involutive := by
    intro x
    simp only [Equiv.swap_apply_self]
    rw [M.involutive (Equiv.swap (M.mate a) b x), Equiv.swap_apply_self]
  noFixed := by
    intro x hx
    have h := congrArg (Equiv.swap (M.mate a) b) hx
    exact M.noFixed _ (by simpa only [Equiv.swap_apply_self] using h)

/-- One genuine DCJ: cut `a--mate(a)` and `b--mate(b)`, then reconnect
`a--b` and `mate(a)--mate(b)`.  Every usual two-edge reconnection has this form. -/
def DCJ (M N : Matching α) : Prop :=
  ∃ a b, a ≠ b ∧ M.mate a ≠ b ∧ N = force M a b

noncomputable def gain [Fintype α] (q : Matching α → Matching α → ℝ)
    (M : Matching α) (a b : α) : ℝ := by
  classical
  exact ∑ N : {N : Matching α // DCJ M N ∧ N.mate a = b}, q M N.val

noncomputable def loss [Fintype α] (q : Matching α → Matching α → ℝ)
    (M : Matching α) (a b : α) : ℝ := by
  classical
  exact ∑ N : {N : Matching α // DCJ M N ∧ N.mate a ≠ b}, q M N.val

/-- Strong lumpability of every adjacency bit, stated as its standard
finite-generator criterion. The source state is absent for `gain`, present for `loss`. -/
def AdjacencyLumpable [Fintype α] (q : Matching α → Matching α → ℝ) : Prop :=
  ∀ a b, a ≠ b →
    (∀ M N, M.mate a ≠ b → N.mate a ≠ b → gain q M a b = gain q N a b) ∧
    (∀ M N, M.mate a = b → N.mate a = b → loss q M a b = loss q N a b)

def Uniform (q : Matching α → Matching α → ℝ) : Prop :=
  ∃ c : ℝ, ∀ M N, DCJ M N → q M N = c

def GainOscillation [Fintype α] (q : Matching α → Matching α → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, a ≠ b → ∀ M N, M.mate a ≠ b → N.mate a ≠ b →
    |gain q M a b - gain q N a b| ≤ ε

def smallMate : Fin 3 → Fin 4 → Fin 4 :=
  ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

def small (i : Fin 3) : Matching (Fin 4) where
  mate := smallMate i
  involutive := by intro x; fin_cases i <;> fin_cases x <;> decide
  noFixed := by intro x; fin_cases i <;> fin_cases x <;> decide

def smallEnd : Fin 3 → Fin 4 := ![1, 2, 3]

def other (j : Fin 3) : Fin 3 := if j = 0 then 1 else 0

def TargetRates (q : Matching (Fin 4) → Matching (Fin 4) → ℝ) : Prop :=
  ∃ r : Fin 3 → ℝ, ∀ i j, i ≠ j → q (small i) (small j) = r j

def smallRate (_M N : Matching (Fin 4)) : ℝ := (N.mate 0).val

/-- The fifteen concrete perfect matchings on six extremities, in lexicographic order. -/
def sharpMate : Fin 15 → Fin 6 → Fin 6 :=
  ![![1,0,3,2,5,4], ![1,0,4,5,2,3], ![1,0,5,4,3,2],
    ![2,3,0,1,5,4], ![2,4,0,5,1,3], ![2,5,0,4,3,1],
    ![3,2,1,0,5,4], ![3,4,5,0,1,2], ![3,5,4,0,2,1],
    ![4,2,1,5,0,3], ![4,3,5,1,0,2], ![4,5,3,2,0,1],
    ![5,2,1,4,3,0], ![5,3,4,1,2,0], ![5,4,3,2,1,0]]

def sharp (i : Fin 15) : Matching (Fin 6) where
  mate := sharpMate i
  involutive := by intro x; fin_cases i <;> fin_cases x <;> decide
  noFixed := by intro x; fin_cases i <;> fin_cases x <;> decide

def newlyCreated (M N : Matching (Fin 6)) (a b : Fin 6) : Bool :=
  decide (N.mate a = b ∧ M.mate a ≠ b)

/-- Distance levels from the created-edge pair {01,23}; only allowed events matter. -/
def sharpLevel (M N : Matching (Fin 6)) : ℕ :=
  if newlyCreated M N 0 1 && newlyCreated M N 2 3 then 0
  else if newlyCreated M N 0 1 || newlyCreated M N 2 3 then 1
  else if (newlyCreated M N 0 2 && newlyCreated M N 1 3) ||
      (newlyCreated M N 0 3 && newlyCreated M N 1 2) then 3
  else 2

def sharpRate (M N : Matching (Fin 6)) : ℝ := 1 + sharpLevel M N

end AdjacencyRigidity
-- END SHARED DEFINITIONS

namespace AdjacencyRigidityChallenge
open AdjacencyRigidity
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Lemma 1: unique creation. -/
theorem creation_unique {M N : Matching α} {a b : α}
    (old : M.mate a ≠ b) (step : DCJ M N) (new : N.mate a = b) :
    N = force M a b := by
  sorry

/-- Lemma 1: creation rate. -/
theorem gain_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (hold : M.mate a ≠ b) :
    gain q M a b = q M (force M a b) := by
  sorry

/-- Lemma 1: destruction count. -/
theorem loss_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (present : M.mate a = b) {c : ℝ}
    (uniform : ∀ N, DCJ M N → q M N = c) :
    loss q M a b = (Fintype.card α - 2 : ℕ) * c := by
  sorry

/-- Lemma 2: two-edge completion. -/
theorem complete_two (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a = b ∧ S.mate c = d := by
  sorry

/-- Lemma 2: common creation. -/
theorem common_creation (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a ≠ b ∧ S.mate c ≠ d ∧
      force S a b = force S c d := by
  sorry

/-- Theorem 3: quantitative rigidity. -/
theorem quantitative_rigidity (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ} (osc : GainOscillation q ε)
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R) :
    |q M N - q P R| ≤ 3 * ε := by
  sorry

/-- Corollary 4: certificate of model mismatch. -/
theorem bias_witness (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ}
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R)
    (gap : 3 * ε < |q M N - q P R|) :
    ∃ a b, a ≠ b ∧ ∃ S T : Matching α, S.mate a ≠ b ∧ T.mate a ≠ b ∧
      ε < |gain q S a b - gain q T a b| := by
  sorry

/-- Theorem 5: gain condition suffices. -/
theorem zero_gain_oscillation_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) (osc : GainOscillation q 0) : Uniform q := by
  sorry

/-- Theorem 5: converse. -/
theorem uniform_lumpable (q : Matching α → Matching α → ℝ)
    (h : Uniform q) : AdjacencyLumpable q := by
  sorry

/-- Theorem 5: exact classification. -/
theorem adjacency_lumpable_iff_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) : AdjacencyLumpable q ↔ Uniform q := by
  sorry

/-- Theorem 6: concrete four-extremity state space. -/
theorem small_exhaust (M : Matching (Fin 4)) : ∃ i : Fin 3, M = small i := by
  sorry

/-- Theorem 6: target-rate classification. -/
theorem two_gene_classification (q : Matching (Fin 4) → Matching (Fin 4) → ℝ) :
    AdjacencyLumpable q ↔ TargetRates q := by
  sorry

/-- Theorem 6: sharp size threshold. -/
theorem two_gene_nonuniform : AdjacencyLumpable smallRate ∧ ¬Uniform smallRate := by
  sorry

/-- Theorem 7: optimal quantitative constant. -/
theorem quantitative_constant_sharp :
    (∀ M N : Matching (Fin 6), 0 < sharpRate M N) ∧
    GainOscillation sharpRate 1 ∧
    DCJ (sharp 3) (sharp 0) ∧ DCJ (sharp 0) (sharp 3) ∧
    |sharpRate (sharp 3) (sharp 0) - sharpRate (sharp 0) (sharp 3)| = 3 := by
  sorry

end AdjacencyRigidityChallenge
