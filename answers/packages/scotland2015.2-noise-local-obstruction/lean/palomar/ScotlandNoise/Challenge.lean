import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace ScotlandNoise

inductive Mask where
  | zero | one | both
  deriving DecidableEq, Fintype

def mergeMask : Mask → Mask → Mask
  | .zero, .zero => .zero
  | .one, .one => .one
  | .zero, .one => .both
  | .one, .zero => .both
  | .both, b => b
  | a, .both => a

def mergeIncrement : Mask → Mask → ℤ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

structure Message where
  state : Mask
  cost : ℤ
  deriving DecidableEq

def leafMessage (b : Bool) : Message :=
  ⟨if b then .one else .zero, 0⟩

def mergeMessage (a b : Message) : Message :=
  ⟨mergeMask a.state b.state,
    a.cost + b.cost + mergeIncrement a.state b.state⟩

inductive Tree (α : Type*) where
  | leaf (a : α)
  | fork (left right : Tree α)
  deriving DecidableEq

def evalMessages {α : Type*} (m : α → Message) : Tree α → Message
  | .leaf a => m a
  | .fork l r => mergeMessage (evalMessages m l) (evalMessages m r)

def eval {α : Type*} (χ : α → Bool) (T : Tree α) : Message :=
  evalMessages (fun a => leafMessage (χ a)) T

def graft {α β : Type*} (q : α → Tree β) : Tree α → Tree β
  | .leaf a => q a
  | .fork l r => .fork (graft q l) (graft q r)

def mapTree {α β : Type*} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (mapTree f l) (mapTree f r)

def combBackbone : (r : ℕ) → Tree (Fin (r + 1))
  | 0 => .leaf 0
  | r + 1 => .fork (.leaf 0) (mapTree Fin.succ (combBackbone r))

def leaves {α : Type*} : Tree α → Multiset α
  | .leaf a => {a}
  | .fork l r => leaves l + leaves r

def leafSum {α : Type*} (f : α → ℤ) : Tree α → ℤ
  | .leaf a => f a
  | .fork l r => leafSum f l + leafSum f r

def occurrences {α : Type*} [DecidableEq α] (a : α) : Tree α → ℕ
  | .leaf b => if b = a then 1 else 0
  | .fork l r => occurrences a l + occurrences a r

def quartet {ι : Type*} (i : ι) (q : Fin 3) : Tree (ι × Fin 4) :=
  if q = 0 then
    .fork (.fork (.leaf (i, 0)) (.leaf (i, 1)))
      (.fork (.leaf (i, 2)) (.leaf (i, 3)))
  else if q = 1 then
    .fork (.fork (.leaf (i, 0)) (.leaf (i, 2)))
      (.fork (.leaf (i, 1)) (.leaf (i, 3)))
  else
    .fork (.fork (.leaf (i, 0)) (.leaf (i, 3)))
      (.fork (.leaf (i, 1)) (.leaf (i, 2)))

def familyTree {ι : Type*} (B : ScotlandNoise.Tree ι) (σ : ι → Fin 3) :=
  graft (fun i => quartet i (σ i)) B

def trueTree {ι : Type*} (B : ScotlandNoise.Tree ι) := familyTree B (fun _ => 0)

def localMessage (v : Fin 4 → Bool) (q : Fin 3) : Message :=
  eval (fun x : Unit × Fin 4 => v x.2) (quartet () q)

def supports (v : Fin 4 → Bool) (q : Fin 3) : Prop :=
  if q = 0 then v 0 = v 1 ∧ v 2 = v 3 ∧ v 0 ≠ v 2
  else if q = 1 then v 0 = v 2 ∧ v 1 = v 3 ∧ v 0 ≠ v 1
  else v 0 = v 3 ∧ v 1 = v 2 ∧ v 0 ≠ v 1

instance (v : Fin 4 → Bool) (q : Fin 3) : Decidable (supports v q) :=
  by unfold supports; infer_instance

def vote (v : Fin 4 → Bool) (q : Fin 3) : ℤ := if supports v q then 1 else 0

def baseCost (v : Fin 4 → Bool) : ℤ :=
  (localMessage v 0).cost + vote v 0

def score {α κ : Type*} [Fintype κ] (T : Tree α) (D : κ → α → Bool) : ℤ :=
  ∑ j, (eval (D j) T).cost

def votes {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (i : ι) (q : Fin 3) : ℤ :=
  ∑ j, vote (fun k => D j (i, k)) q

def IsMP {α κ : Type*} [Fintype κ] (T : Tree α) (D : κ → α → Bool) : Prop :=
  ∀ U : Tree α, leaves U = leaves T → score T D ≤ score U D

def IsFamilyMP {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) : Prop :=
  ∀ σ : ι → Fin 3, score (trueTree B) D ≤ score (familyTree B σ) D

abbrev NoiseBlock := Fin 3 → Fin 4 → Bool

def noiseVotes (w : NoiseBlock) (q : Fin 3) : ℤ := ∑ j, vote (w j) q

def localSafe (w : NoiseBlock) : Prop :=
  ∀ q : Fin 3, noiseVotes w q ≤ noiseVotes w 0 + 2

instance (w : NoiseBlock) : Decidable (localSafe w) :=
  by unfold localSafe; infer_instance

def repair (w : NoiseBlock) : Fin 3 :=
  if ∀ j, supports (w j) 1 then 1
  else if ∀ j, supports (w j) 2 then 2 else 0

def bestChoice (a b c : ℤ) : Fin 3 :=
  if b ≤ a ∧ c ≤ a then 0 else if c ≤ b then 1 else 2

def observedRepair {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (i : ι) : Fin 3 :=
  bestChoice (votes D i 0) (votes D i 1) (votes D i 2)

def combined {ι κ : Type*} (D : κ → (ι × Fin 4) → Bool)
    (w : ι → NoiseBlock) : (κ ⊕ Fin 3) → (ι × Fin 4) → Bool
  | .inl j, x => D j x
  | .inr j, x => w x.1 j x.2

def SignalAllowance {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) : Prop :=
  ∀ i q, votes D i 0 - votes D i q ≤ 2

def ExactSignal {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) : Prop :=
  ∀ i q, votes D i q = if q = 0 then 2 else 0

def cherryCharacter {ι : Type*} [DecidableEq ι]
    (i : ι) (s : Bool) (x : ι × Fin 4) : Bool :=
  decide (x.1 = i) && (if s then decide (2 ≤ x.2.val) else decide (x.2.val < 2))

def canonicalSignal {ι β : Type*} [DecidableEq ι]
    (macroPattern : β → ι → Bool) : ((ι × Bool) ⊕ β) → (ι × Fin 4) → Bool
  | .inl (i, s), x => cherryCharacter i s x
  | .inr j, x => macroPattern j x.1

noncomputable def mpProbability {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) : ℝ := by
  classical
  exact (Fintype.card {w : ι → NoiseBlock // IsMP (trueTree B) (combined D w)} : ℝ) /
    Fintype.card (ι → NoiseBlock)

noncomputable def familyProbability {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) : ℝ := by
  classical
  exact (Fintype.card {w : ι → NoiseBlock // IsFamilyMP B (combined D w)} : ℝ) /
    Fintype.card (ι → NoiseBlock)

end ScotlandNoise
-- END SHARED DEFINITIONS

namespace ScotlandNoiseChallenge
open ScotlandNoise

theorem quartet_table :
    ∀ (v : Fin 4 → Bool) (q : Fin 3),
      (localMessage v q).state = (localMessage v 0).state ∧
      (localMessage v q).cost = baseCost v - vote v q := by
  sorry

theorem family_cost_difference {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B σ) D = score (trueTree B) D +
      leafSum (fun i => votes D i 0 - votes D i (σ i)) B := by
  sorry

theorem family_optimal_iff {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) :
    IsFamilyMP B D ↔ ∀ i q, votes D i q ≤ votes D i 0 := by
  sorry

theorem mp_implies_family {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (h : IsMP (trueTree B) D) : IsFamilyMP B D := by
  sorry

theorem unsafe_iff : ∀ w : NoiseBlock,
    ¬localSafe w ↔ (∀ j, supports (w j) 1) ∨ (∀ j, supports (w j) 2) := by
  sorry

theorem local_safe_card : Fintype.card {w : NoiseBlock // localSafe w} = 4080 := by
  sorry

theorem three_noise_mp_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : SignalAllowance D) :
    mpProbability B D ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  sorry

theorem three_noise_family_exact {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) :
    familyProbability B D = (255 / 256 : ℝ) ^ Fintype.card ι := by
  sorry

theorem repair_gain_count {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    score (familyTree B (fun i => repair (w i))) (combined D w) =
      score (trueTree B) (combined D w) -
        ((Finset.univ.filter (fun i => ¬localSafe (w i))).card : ℤ) := by
  sorry

theorem survival_tends_to_zero :
    Filter.Tendsto (fun r : ℕ => (255 / 256 : ℝ) ^ r) Filter.atTop (nhds 0) := by
  sorry

theorem canonical_exactSignal {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] (macroPattern : β → ι → Bool) :
    ExactSignal (canonicalSignal macroPattern) := by
  sorry

theorem canonical_mp_bound {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : ScotlandNoise.Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    mpProbability B (canonicalSignal macroPattern) ≤ (255 / 256 : ℝ) ^ Fintype.card ι := by
  sorry

theorem canonical_family_exact {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : ScotlandNoise.Tree ι) (macroPattern : β → ι → Bool) (hB : ∀ i, occurrences i B = 1) :
    familyProbability B (canonicalSignal macroPattern) = (255 / 256 : ℝ) ^ Fintype.card ι := by
  sorry

theorem comb_unique (r : ℕ) : ∀ i, occurrences i (combBackbone r) = 1 := by
  sorry

theorem every_size_bound (r : ℕ) {β : Type*} [Fintype β]
    (macroPattern : β → Fin (r + 1) → Bool) :
    mpProbability (combBackbone r) (canonicalSignal macroPattern) ≤
      (255 / 256 : ℝ) ^ (r + 1) := by
  sorry

theorem canonical_character_count {ι β : Type*} [Fintype ι] [Fintype β] :
    Fintype.card ((ι × Bool) ⊕ β) = 2 * Fintype.card ι + Fintype.card β := by
  sorry

theorem full_split_count (r : ℕ) (hr : 2 ≤ r) :
    2 * r + (2 * r - 3) = 4 * r - 3 := by
  sorry

theorem label_count {ι : Type*} [Fintype ι] :
    Fintype.card (ι × Fin 4) = 4 * Fintype.card ι := by
  sorry

theorem observed_repair_eq {ι κ : Type*} [Fintype κ]
    (D : κ → (ι × Fin 4) → Bool) (hD : ExactSignal D) (w : ι → NoiseBlock) :
    observedRepair (combined D w) = fun i => repair (w i) := by
  sorry

theorem observed_repair_optimal {ι κ : Type*} [Fintype κ]
    (B : ScotlandNoise.Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B (observedRepair D)) D ≤ score (familyTree B σ) D := by
  sorry

end ScotlandNoiseChallenge
