import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace Collinear
noncomputable section

structure Anchor where
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

def follows (k : ℕ) (a b : Anchor) : Prop :=
  a.q < b.q ∧ a.r < b.r ∧
    ((a.q + k ≤ b.q ∧ a.r + k ≤ b.r) ∨ b.q + a.r = a.q + b.r)

instance (k : ℕ) (a b : Anchor) : Decidable (follows k a b) :=
  by unfold follows; infer_instance

def site (a : Anchor) (t : ℕ) : ℕ × ℕ := (a.q + t, a.r + t)

def footprint (k : ℕ) (a : Anchor) : Finset (ℕ × ℕ) :=
  (Finset.range k).image (site a)

def orderedSites (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ t ∈ s, p.1 < t.1 ↔ p.2 < t.2

def fresh (k : ℕ) (a b : Anchor) : Finset (ℕ × ℕ) :=
  (Finset.Ico (a.q + k - b.q) k).image (site b)

def full (k : ℕ) (w : ℕ → ℕ → ℝ) (a : Anchor) : ℝ :=
  ∑ t ∈ Finset.range k, w (a.q + t) (a.r + t)

def increment (k : ℕ) (w : ℕ → ℕ → ℝ) (a b : Anchor) : ℝ :=
  ∑ t ∈ Finset.Ico (a.q + k - b.q) k, w (b.q + t) (b.r + t)

/- A chain records its actual union of mapped (query, reference) sites.
   Each step charges only the fresh suffix of the new anchor. -/
inductive Chain (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) :
    Anchor → Finset (ℕ × ℕ) → ℝ → Prop
  | single {a : Anchor} (ha : a ∈ anchors) :
      Chain k w anchors a (footprint k a) (full k w a)
  | step {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
      (previous : Chain k w anchors a s v) (hb : b ∈ anchors)
      (hab : follows k a b) :
      Chain k w anchors b (s ∪ footprint k b) (v + increment k w a b)

def feasibleValue (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (v : ℝ) : Prop :=
  v = 0 ∨ ∃ a s, Chain k w anchors a s v

def maxList (base : ℝ) : List ℝ → ℝ
  | [] => base
  | x :: xs => max x (maxList base xs)

/- n is a bound on the number of predecessor steps.  The executable uses the
   equivalent acyclic table recurrence, rather than expanding this definition. -/
def dp (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) : ℕ → Anchor → ℝ
  | 0, a => full k w a
  | n + 1, a =>
      maxList (full k w a)
        (((anchors.filter fun b => decide (follows k b a))).map
          fun b => dp k w anchors n b + increment k w b a)

def optimum (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ) : ℝ :=
  maxList 0 (anchors.map fun a => dp k w anchors n a)

def upperTable (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) : Prop :=
  (∀ a ∈ anchors, full k w a ≤ d a) ∧
    ∀ a ∈ anchors, ∀ b ∈ anchors, follows k a b →
      d a + increment k w a b ≤ d b

def attainedTable (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) : Prop :=
  ∀ a ∈ anchors, ∃ s, Chain k w anchors a s (d a)

end
end Collinear
-- END SHARED DEFINITIONS

-- BEGIN COUNTEREXAMPLE DEFINITIONS
namespace Collinear
noncomputable section

abbrev DNA := Fin 4

/-- The preferred base has probability 1/2; each other base has probability 1/6. -/
def emit (c a : DNA) : ℝ≥0 := if c = a then 1 / 2 else 1 / 6

/-- Restricted to positions 0,...,2k-1, this is A^k C A^(k-1). -/
def centerS (k i : ℕ) : DNA := if i = k then 1 else 0

/-- Restricted to positions 0,...,2k-1, this is A^(k-1) C A^k. -/
def centerT (k i : ℕ) : DNA := if i + 1 = k then 1 else 0

def windowScore (center : ℕ → DNA) (k j : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  ∏ t : Fin k, emit (center (j + t.val)) (word t)

/-- There are exactly k+1 length-k windows in a length-2k profile. -/
def dbScore (center : ℕ → DNA) (k : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  (Finset.range (k + 1)).sup fun j => windowScore center k j word

def dbVector (center : ℕ → DNA) (k : ℕ) : (Fin k → DNA) → ℝ≥0 :=
  fun word => dbScore center k word

/-- Full ordered matching of preferred symbols, without reusing either position. -/
def FullCollinear (query reference : ℕ → DNA) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin n, StrictMono f ∧
    ∀ i : Fin n, query i.val = reference (f i).val

end
end Collinear
-- END COUNTEREXAMPLE DEFINITIONS

-- BEGIN TREE DEFINITIONS
namespace Collinear.JC
noncomputable section

def kernel (a b : DNA) : ℚ≥0 := if a = b then 5 / 8 else 1 / 8
def doubleKernel (a b : DNA) : ℚ≥0 := if a = b then 7 / 16 else 3 / 16

def referenceMass (a b c : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * doubleKernel z a * doubleKernel z b * doubleKernel z c

def midpointMass (a b c x : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * kernel z x * kernel x a * doubleKernel z b * doubleKernel z c

def leafMass (a b c x : DNA) : ℚ≥0 :=
  ∑ u : DNA, midpointMass a b c u * kernel u x

def posterior (leaf : Bool) (a b c x : DNA) : ℚ≥0 :=
  (if leaf then leafMass a b c x else midpointMass a b c x) / referenceMass a b c

/- A literal joint term on centre z, two midpoints u,v, two ghost leaves x,y,
   and observed tips a,b,c. The third pendant edge is already composed. -/
def joint (a b c z u v x y : DNA) : ℚ≥0 :=
  (1 / 4) * kernel z u * kernel u a * kernel u x *
    kernel z v * kernel v b * kernel v y * doubleKernel z c

def background (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then (if x = 0 then 223 / 424 else 67 / 424)
  else (if x = 0 then 85 / 106 else 7 / 106)

def rowX (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 123 / 264 else if x = 1 then 51 / 264 else 45 / 264
  else if x = 0 then 45 / 66 else if x = 1 then 9 / 66 else 6 / 66

def rowY (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 67 / 264 else if x = 1 then 103 / 264 else 47 / 264
  else if x = 0 then 17 / 66 else if x = 1 then 35 / 66 else 7 / 66

/- Branch false is the first reference pendant edge; true is the second.
   Reference column X=(A,C,A), Y=(C,A,A), B=(A,A,A). -/
def markerRow (leaf branch : Bool) (b : ℕ) (x : DNA) : ℚ≥0 :=
  if b % 2 = 0 then (if branch then rowY leaf x else rowX leaf x)
  else (if branch then rowX leaf x else rowY leaf x)

/- Columns are indexed by (block, offset), with k positions per complete block.
   A block ends with X or Y; its first k-1 positions are B. The final block
   contains only its first k-1 B positions. -/
def blockColumn (leaf branch : Bool) (k b r : ℕ) (x : DNA) : ℚ≥0 :=
  if r + 1 = k then markerRow leaf branch b x else background leaf x

def windowColumn (leaf branch : Bool) (k b r t : ℕ) (x : DNA) : ℚ≥0 :=
  if r + t < k then blockColumn leaf branch k b (r + t) x
  else blockColumn leaf branch k (b + 1) (r + t - k) x

def blockWindowScore (leaf branch : Bool) (k b : ℕ) (r : Fin k)
    (word : Fin k → DNA) : ℚ≥0 :=
  ∏ t : Fin k, windowColumn leaf branch k b r.val t.val (word t)

def pairedSwap (m : ℕ) (b : Fin (2 * m)) : Fin (2 * m) :=
  if h : b.val % 2 = 0 then
    ⟨b.val + 1, by have := b.isLt; omega⟩
  else ⟨b.val - 1, by have := b.isLt; omega⟩

/- This is the complete maximum over the two ghost types and every valid
   length-k window in (B^(k-1) X B^(k-1) Y)^m B^(k-1). -/
def branchDatabase (branch : Bool) (m k : ℕ) (word : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    Finset.univ.sup fun b : Fin (2 * m) =>
      Finset.univ.sup fun r : Fin k => blockWindowScore leaf branch k b.val r word

end
end Collinear.JC
-- END TREE DEFINITIONS

-- BEGIN RISK DEFINITIONS
namespace Collinear.JC
noncomputable section

abbrev MarkerPair := DNA × DNA

def pairP (x : MarkerPair) : ℚ≥0 := rowX true x.1 * rowY true x.2
def pairQ (x : MarkerPair) : ℚ≥0 := rowY true x.1 * rowX true x.2

def budget (a : DNA) : ℚ≥0 :=
  if a = 0 then 91 / 264 else if a = 1 then 73 / 264 else 46 / 264

def pairEnvelope (x : MarkerPair) : ℚ≥0 := budget x.1 * budget x.2

def repeatedP (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairP (word i)

def repeatedQ (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairQ (word i)

def repeatedEnvelope (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairEnvelope (word i)

def backgroundLikelihood (n : ℕ) (word : Fin n → DNA) : ℚ≥0 :=
  ∏ i : Fin n, background true (word i)

/- A full read is reindexed into its ordered marker pairs and its B sites.
   These coordinates retain every observed base; n=(2m+1)(k-1) in the alignment. -/
def fullReadP (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedP m word.1 * backgroundLikelihood n word.2

def fullReadQ (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedQ m word.1 * backgroundLikelihood n word.2

def bayesRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) : ℚ≥0 :=
  (∑ x : Ω, min (p x) (q x)) / 2

/- true predicts P, so its conditional error mass is q; false predicts Q. -/
def decisionRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : ℚ≥0 :=
  (∑ x : Ω, if decision x then q x else p x) / 2

def bayesDecision {Ω : Type*} (p q : Ω → ℚ≥0) (x : Ω) : Bool :=
  decide (q x ≤ p x)

def independentTieRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) (α : ℚ≥0) : ℚ≥0 :=
  α * decisionRisk p q (fun _ => true) + (1 - α) * decisionRisk p q (fun _ => false)

end
end Collinear.JC
-- END RISK DEFINITIONS

-- BEGIN SATURATION DEFINITIONS
namespace Collinear.JC
noncomputable section
local attribute [instance] Classical.propDecidable

abbrev RefColumn := DNA × DNA × DNA
def refProb (c : RefColumn) : ℚ≥0 := referenceMass c.1 c.2.1 c.2.2
def colPosterior (leaf branch : Bool) (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if branch then posterior leaf c.2.1 c.1 c.2.2 a
  else posterior leaf c.1 c.2.1 c.2.2 a
def unanimous (a : DNA) : RefColumn := (a,a,a)
def unanimousBlock (k : ℕ) (w : Fin k → DNA) : Fin k → RefColumn :=
  fun t => unanimous (w t)

def eventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) : ℚ≥0 :=
  ∑ x : Ω, if E x then p x else 0
def iid {Ω : Type*} (p : Ω → ℚ≥0) (N : ℕ) (sample : Fin N → Ω) : ℚ≥0 :=
  ∏ i : Fin N, p (sample i)
def covered {Ω T : Type*} (target : T → Ω) {N : ℕ} (sample : Fin N → Ω) : Prop :=
  ∀ w, ∃ i, sample i = target w

def flatColumn (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) : RefColumn :=
  if hj : j / k < N then
    if ht : j % k < k then A ⟨j/k,hj⟩ ⟨j%k,ht⟩ else unanimous 0
  else unanimous 0
def fullDatabase (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    (Finset.range (n+1-k)).sup fun j =>
      ∏ t : Fin k, colPosterior leaf branch (A (j+t.val)) (w t)
def saturated (k N : ℕ) (A : Fin N → Fin k → RefColumn) : Prop :=
  ∀ branch w, fullDatabase branch (N*k) k (flatColumn k N A) w = (85/106 : ℚ≥0)^k
def failureBound (k N : ℕ) : ℚ≥0 :=
  (4 : ℚ≥0)^k * (1 - (53/2048 : ℚ≥0)^k)^N

def conditionalRead (branch : Bool) (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (q : Fin N → Fin k → DNA) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, colPosterior true branch (A b t) (q b t)
def jointRead (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  iid (iid refProb k) N z.1 * conditionalRead branch k N z.1 z.2

def siteP (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true false c a
def siteQ (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true true c a
def siteEnvelope (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if c = (0,1,0) ∨ c = (1,0,0) then refProb c * budget a
  else (siteP c a + siteQ c a) / 2
def sampleEnvelope (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, siteEnvelope (z.1 b t) (z.2 b t)

end
end Collinear.JC
-- END SATURATION DEFINITIONS

-- BEGIN DATABASE_RISK DEFINITIONS
namespace Collinear.JC
noncomputable section
local attribute [instance] Classical.propDecidable

def swapColumn (c : RefColumn) : RefColumn := (c.2.1,c.1,c.2.2)
def swapAlignment (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    Fin N → Fin k → RefColumn := fun b t => swapColumn (A b t)
def swapObservation (k N : ℕ) :
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) ≃
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) where
  toFun z := (swapAlignment k N z.1,z.2)
  invFun z := (swapAlignment k N z.1,z.2)
  left_inv z := by
    rcases z with ⟨A,q⟩
    congr 1
    funext b t
    rcases A b t with ⟨a,b,c⟩
    rfl
  right_inv z := by
    rcases z with ⟨A,q⟩
    congr 1
    funext b t
    rcases A b t with ⟨a,b,c⟩
    rfl

def databaseView (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) : ℚ≥0 :=
  fullDatabase branch (N*k) k (flatColumn k N A) w

def databaseQueryDecision (k N : ℕ)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : Bool :=
  rule (databaseView k N z.1) z.2

end
end Collinear.JC
-- END DATABASE_RISK DEFINITIONS


noncomputable section
namespace CollinearChallenge
open Collinear Collinear.JC
local attribute [instance] Classical.propDecidable

theorem fresh_after {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ fresh k a b) :
    a.q + k ≤ p.1 ∧ a.r + k ≤ p.2 := by
  sorry

theorem fresh_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) (hab : follows k a b) :
    s ∪ footprint k b = s ∪ fresh k a b ∧ Disjoint s (fresh k a b) := by
  sorry

theorem chain_ordered {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : orderedSites s := by
  sorry

theorem chain_score_is_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v = ∑ p ∈ s, w p.1 p.2 := by
  sorry

theorem chain_le_dp {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ n, a.q ≤ n → v ≤ dp k w anchors n a := by
  sorry

theorem dp_attained (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) (ha : a ∈ anchors) :
    ∃ s, Chain k w anchors a s (dp k w anchors n a) := by
  sorry

theorem optimum_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ)
    (hn : ∀ a ∈ anchors, a.q ≤ n) :
    IsGreatest {v | feasibleValue k w anchors v} (optimum k w anchors n) := by
  sorry

theorem certified_table_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) (hu : upperTable k w anchors d)
    (ha : attainedTable k w anchors d) :
    IsGreatest {v | feasibleValue k w anchors v} (maxList 0 (anchors.map d)) := by
  sorry

theorem emit_pos (c a : DNA) : 0 < emit c a := by
  sorry

theorem emit_sum (c : DNA) : (∑ a : DNA, emit c a) = 1 := by
  sorry

theorem window_in_bounds (k j : ℕ) (hj : j ≤ k) (t : Fin k) :
    j + t.val < 2 * k := by
  sorry

theorem shifted_window (k j : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k (j + 1) word =
      windowScore (centerT k) k j word := by
  sorry

theorem boundary_window (k : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k 0 word =
      windowScore (centerT k) k k word := by
  sorry

theorem same_database (k : ℕ) (word : Fin k → DNA) :
    dbScore (centerS k) k word = dbScore (centerT k) k word := by
  sorry

theorem same_database_vector (k : ℕ) :
    dbVector (centerS k) k = dbVector (centerT k) k := by
  sorry

theorem full_collinear_self (center : ℕ → DNA) (n : ℕ) :
    FullCollinear center center n := by
  sorry

theorem no_full_collinear_shift (k : ℕ) (hk : 0 < k) :
    ¬ FullCollinear (centerS k) (centerT k) (2 * k) := by
  sorry

theorem no_database_decoder (k : ℕ) (hk : 0 < k) :
    ¬ ∃ decoder : ((Fin k → DNA) → ℝ≥0) → Prop,
      ∀ center : ℕ → DNA,
        decoder (dbVector center k) ↔ FullCollinear (centerS k) center (2 * k) := by
  sorry

theorem kernel_positive (a b : DNA) : 0 < kernel a b := by
  sorry

theorem kernel_stochastic (a : DNA) : (∑ b : DNA, kernel a b) = 1 := by
  sorry

theorem kernel_composition (a b : DNA) :
    (∑ x : DNA, kernel a x * kernel x b) = doubleKernel a b := by
  sorry

theorem reference_mass_positive (a b c : DNA) : 0 < referenceMass a b c := by
  sorry

theorem reference_mass_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, referenceMass a b c) = 1 := by
  sorry

theorem midpoint_marginal (a b c : DNA) :
    (∑ x : DNA, midpointMass a b c x) = referenceMass a b c := by
  sorry

theorem leaf_marginal (a b c : DNA) :
    (∑ x : DNA, leafMass a b c x) = referenceMass a b c := by
  sorry

theorem joint_other_ghosts_marginal (a b c z u x : DNA) :
    (∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      (1 / 4) * kernel z u * kernel u a * kernel u x *
        doubleKernel z b * doubleKernel z c := by
  sorry

theorem joint_leaf_marginal (a b c x : DNA) :
    (∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      leafMass a b c x := by
  sorry

theorem joint_midpoint_marginal (a b c u : DNA) :
    (∑ z : DNA, ∑ x : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      midpointMass a b c u := by
  sorry

theorem joint_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, ∑ x : DNA,
      ∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) = 1 := by
  sorry

theorem joint_swap (a b c z u v x y : DNA) :
    joint a b c z u v x y = joint b a c z v u y x := by
  sorry

theorem reference_mass_swap (a b c : DNA) :
    referenceMass a b c = referenceMass b a c := by
  sorry

theorem posterior_stochastic (leaf : Bool) (a b c : DNA) :
    (∑ x : DNA, posterior leaf a b c x) = 1 := by
  sorry

theorem posterior_background (leaf : Bool) (x : DNA) :
    posterior leaf 0 0 0 x = background leaf x := by
  sorry

theorem posterior_X (leaf : Bool) (x : DNA) :
    posterior leaf 0 1 0 x = rowX leaf x := by
  sorry

theorem posterior_Y (leaf : Bool) (x : DNA) :
    posterior leaf 1 0 0 x = rowY leaf x := by
  sorry

theorem rows_positive (leaf : Bool) (x : DNA) :
    0 < background leaf x ∧ 0 < rowX leaf x ∧ 0 < rowY leaf x := by
  sorry

theorem rows_stochastic (leaf : Bool) :
    (∑ x : DNA, background leaf x) = 1 ∧ (∑ x : DNA, rowX leaf x) = 1 ∧
      (∑ x : DNA, rowY leaf x) = 1 := by
  sorry

theorem window_coordinates (k b : ℕ) (r t : Fin k) :
    (r.val + t.val < k → b * k + (r.val + t.val) = b * k + r.val + t.val) ∧
    (¬ r.val + t.val < k →
      (b + 1) * k + (r.val + t.val - k) = b * k + r.val + t.val ∧
      r.val + t.val - k + 1 < k) := by
  sorry

theorem window_column_shape (leaf branch : Bool) (k b : ℕ) (r t : Fin k) (x : DNA) :
    windowColumn leaf branch k b r.val t.val x =
      if r.val + t.val + 1 = k then markerRow leaf branch b x else background leaf x := by
  sorry

theorem paired_swap_parity (m : ℕ) (b : Fin (2 * m)) :
    ((pairedSwap m b).val % 2 = 0) ↔ ¬ (b.val % 2 = 0) := by
  sorry

theorem paired_swap_involution (m : ℕ) (b : Fin (2 * m)) :
    pairedSwap m (pairedSwap m b) = b := by
  sorry

theorem marker_swap (leaf : Bool) (m : ℕ) (b : Fin (2 * m)) (x : DNA) :
    markerRow leaf false b.val x = markerRow leaf true (pairedSwap m b).val x := by
  sorry

theorem block_window_swap (leaf : Bool) (m k : ℕ) (b : Fin (2 * m))
    (r : Fin k) (word : Fin k → DNA) :
    blockWindowScore leaf false k b.val r word =
      blockWindowScore leaf true k (pairedSwap m b).val r word := by
  sorry

theorem both_ghost_databases_equal (m k : ℕ) (word : Fin k → DNA) :
    branchDatabase false m k word = branchDatabase true m k word := by
  sorry

theorem any_vote_aggregation_ties (m k : ℕ) (words : List (Fin k → DNA))
    (aggregate : List ℚ≥0 → ℝ) :
    aggregate (words.map (branchDatabase false m k)) =
      aggregate (words.map (branchDatabase true m k)) := by
  sorry

theorem bayes_le_decision {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : bayesRisk p q ≤ decisionRisk p q decision := by
  sorry

theorem bayes_decision_attains {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) :
    decisionRisk p q (bayesDecision p q) = bayesRisk p q := by
  sorry

theorem constant_decision_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1) (b : Bool) :
    decisionRisk p q (fun _ => b) = 1 / 2 := by
  sorry

theorem independent_tie_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1)
    (α : ℚ≥0) (hα : α ≤ 1) : independentTieRisk p q α = 1 / 2 := by
  sorry

theorem common_factor_risk {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (p q : Ω → ℚ≥0) (s : Λ → ℚ≥0) (hs : (∑ y : Λ, s y) = 1) :
    bayesRisk (fun z : Ω × Λ => p z.1 * s z.2)
      (fun z : Ω × Λ => q z.1 * s z.2) = bayesRisk p q := by
  sorry

theorem pair_masses :
    (∑ x : MarkerPair, pairP x) = 1 ∧
    (∑ x : MarkerPair, pairQ x) = 1 ∧
    (∑ x : MarkerPair, pairEnvelope x) = 1024 / 1089 := by
  sorry

theorem pair_bayes_risk : bayesRisk pairP pairQ = 1401 / 3872 := by
  sorry

theorem pair_strict_gain : bayesRisk pairP pairQ < 1 / 2 := by
  sorry

theorem repeated_masses (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedP m word) = 1 ∧
    (∑ word : Fin m → MarkerPair, repeatedQ m word) = 1 := by
  sorry

theorem background_likelihood_mass (n : ℕ) :
    (∑ word : Fin n → DNA, backgroundLikelihood n word) = 1 := by
  sorry

theorem full_read_masses (m n : ℕ) :
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadP m n word) = 1 ∧
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadQ m n word) = 1 := by
  sorry

theorem full_read_risk (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) = bayesRisk (repeatedP m) (repeatedQ m) := by
  sorry

theorem repeated_one_risk : bayesRisk (repeatedP 1) (repeatedQ 1) = bayesRisk pairP pairQ := by
  sorry

theorem full_read_one_pair_risk (n : ℕ) :
    bayesRisk (fullReadP 1 n) (fullReadQ 1 n) = 1401 / 3872 := by
  sorry

theorem budget_certificate (a : DNA) : rowX true a * rowY true a ≤ (budget a) ^ 2 := by
  sorry

theorem pair_envelope_certificate (x : MarkerPair) : pairP x * pairQ x ≤ pairEnvelope x ^ 2 := by
  sorry

theorem repeated_envelope_certificate (m : ℕ) (word : Fin m → MarkerPair) :
    repeatedP m word * repeatedQ m word ≤ repeatedEnvelope m word ^ 2 := by
  sorry

theorem min_le_envelope (p q c : ℚ≥0) (h : p * q ≤ c ^ 2) : min p q ≤ c := by
  sorry

theorem repeated_envelope_mass (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedEnvelope m word) = (1024 / 1089 : ℚ≥0) ^ m := by
  sorry

theorem repeated_risk_bound (m : ℕ) :
    bayesRisk (repeatedP m) (repeatedQ m) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  sorry

theorem full_read_risk_bound (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  sorry

theorem full_read_strict_gain (m n : ℕ) (hm : m ≠ 0) :
    bayesRisk (fullReadP m n) (fullReadQ m n) < 1 / 2 := by
  sorry

theorem tied_vote_risk (m n : ℕ) (b : Bool) :
    decisionRisk (fullReadP m n) (fullReadQ m n) (fun _ => b) = 1 / 2 := by
  sorry

theorem iid_total {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (N : ℕ) :
    (∑ sample : Fin N → Ω, iid p N sample) = (∑ x : Ω, p x)^N := by
  sorry

theorem event_complement {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) :
    eventMass p E + eventMass p (fun x => ¬ E x) = ∑ x : Ω, p x := by
  sorry

theorem event_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E F : Ω → Prop)
    (h : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  sorry

theorem event_union_bound {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : Ω → ℚ≥0) (E : T → Ω → Prop) :
    eventMass p (fun x => ∃ t, E t x) ≤ ∑ t : T, eventMass p (E t) := by
  sorry

theorem iid_restrict {Ω : Type*} (p : Ω → ℚ≥0) (E : Ω → Prop)
    (N : ℕ) (sample : Fin N → Ω) :
    iid (fun x => if E x then p x else 0) N sample =
      if ∀ i, E (sample i) then iid p N sample else 0 := by
  sorry

theorem iid_event_all {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, E (sample i)) = (eventMass p E)^N := by
  sorry

theorem iid_misses {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (t : Ω) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, sample i ≠ t) = (1-p t)^N := by
  sorry

theorem coupon_failure {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]
    (p : Ω → ℚ≥0) (hp : (∑ x : Ω, p x) = 1)
    (target : T → Ω) (a : ℚ≥0) (ha : ∀ w, p (target w) = a) (N : ℕ) :
    eventMass (iid p N) (fun sample => ¬ covered target sample) ≤
      Fintype.card T * (1-a)^N := by
  sorry

theorem ref_prob_total : (∑ c : RefColumn, refProb c) = 1 := by
  sorry

theorem ref_prob_unanimous (a : DNA) : refProb (unanimous a) = 53/2048 := by
  sorry

theorem posterior_cap (leaf : Bool) (a b c x : DNA) : posterior leaf a b c x ≤ 85/106 := by
  sorry

theorem posterior_unanimous (a : DNA) : posterior false a a a a = 85/106 := by
  sorry

theorem col_posterior_total (leaf branch : Bool) (c : RefColumn) :
    (∑ a : DNA, colPosterior leaf branch c a) = 1 := by
  sorry

theorem flat_column_at (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (b : Fin N) (t : Fin k) : flatColumn k N A (b.val*k+t.val) = A b t := by
  sorry

theorem full_database_cap (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) :
    fullDatabase branch n k A w ≤ (85/106 : ℚ≥0)^k := by
  sorry

theorem covered_saturates (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (hA : covered (unanimousBlock k) A) : saturated k N A := by
  sorry

theorem unanimous_block_mass (k : ℕ) (w : Fin k → DNA) :
    iid refProb k (unanimousBlock k w) = (53/2048 : ℚ≥0)^k := by
  sorry

theorem reference_sample_total (k N : ℕ) :
    (∑ A : Fin N → Fin k → RefColumn, iid (iid refProb k) N A) = 1 := by
  sorry

theorem uncovered_probability (k N : ℕ) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ covered (unanimousBlock k) A) ≤
      failureBound k N := by
  sorry

theorem saturation_probability (k N : ℕ) (hk : 0 < k) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ saturated k N A) ≤ failureBound k N := by
  sorry

theorem conditional_read_total (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, conditionalRead branch k N A q) = 1 := by
  sorry

theorem joint_reference_marginal (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, jointRead branch k N (A,q)) =
      iid (iid refProb k) N A := by
  sorry

theorem joint_read_total (branch : Bool) (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), jointRead branch k N z) = 1 := by
  sorry

theorem decision_event_lower {A Q : Type*} [Fintype A] [Fintype Q]
    (p q : A × Q → ℚ≥0) (r : A → ℚ≥0) (E : A → Prop)
    (decision : A × Q → Bool) (tie : A → Bool)
    (hp : ∀ a, (∑ x : Q, p (a,x)) = r a)
    (hq : ∀ a, (∑ x : Q, q (a,x)) = r a)
    (hd : ∀ a, E a → ∀ x, decision (a,x) = tie a) :
    eventMass r E / 2 ≤ decisionRisk p q decision := by
  sorry

theorem tied_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (tie : (Fin N → Fin k → RefColumn) → Bool)
    (hd : ∀ A, saturated k N A → ∀ q, decision (A,q) = tie A) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  sorry

theorem joint_read_product (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead branch k N z =
      ∏ b : Fin N, ∏ t : Fin k, refProb (z.1 b t) * colPosterior true branch (z.1 b t) (z.2 b t) := by
  sorry

theorem site_envelope_certificate (c : RefColumn) (a : DNA) :
    siteP c a * siteQ c a ≤ siteEnvelope c a ^ 2 := by
  sorry

theorem site_envelope_total : (∑ c : RefColumn, ∑ a : DNA, siteEnvelope c a) = 1023/1024 := by
  sorry

theorem product_envelope {I : Type*} [Fintype I] (p q c : I → ℚ≥0)
    (h : ∀ i, p i * q i ≤ c i ^ 2) :
    (∏ i : I, p i) * (∏ i : I, q i) ≤ (∏ i : I, c i)^2 := by
  sorry

theorem sample_envelope_certificate (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead false k N z * jointRead true k N z ≤ sampleEnvelope k N z ^ 2 := by
  sorry

theorem sample_envelope_total (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), sampleEnvelope k N z) =
      (1023/1024 : ℚ≥0)^(k*N) := by
  sorry

theorem unconditional_bayes_bound (k N : ℕ) :
    bayesRisk (jointRead false k N) (jointRead true k N) ≤ (1023/1024 : ℚ≥0)^(k*N)/2 := by
  sorry

theorem column_swap_identities (c : RefColumn) :
    swapColumn (swapColumn c) = c ∧ refProb (swapColumn c) = refProb c ∧
    ∀ leaf branch a, colPosterior leaf branch (swapColumn c) a =
      colPosterior leaf (!branch) c a := by
  sorry

theorem alignment_swap_identities (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    swapAlignment k N (swapAlignment k N A) = A ∧
    iid (iid refProb k) N (swapAlignment k N A) = iid (iid refProb k) N A := by
  sorry

theorem flat_column_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) :
    flatColumn k N (swapAlignment k N A) j = swapColumn (flatColumn k N A j) := by
  sorry

theorem database_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) :
    databaseView k N (swapAlignment k N A) branch w = databaseView k N A (!branch) w := by
  sorry

theorem saturation_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    saturated k N (swapAlignment k N A) ↔ saturated k N A := by
  sorry

theorem joint_read_swap (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) (branch : Bool) :
    jointRead branch k N (swapObservation k N z) = jointRead (!branch) k N z := by
  sorry

theorem invariant_event_risk {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω)
    (p q : Ω → ℚ≥0) (E : Ω → Prop) (decision : Ω → Bool)
    (hp : ∀ x, p (e x) = q x) (hq : ∀ x, q (e x) = p x)
    (hE : ∀ x, E (e x) ↔ E x)
    (hd : ∀ x, E x → decision (e x) = decision x) :
    eventMass p E / 2 ≤ decisionRisk p q decision := by
  sorry

theorem swap_invariant_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (hd : ∀ z, saturated k N z.1 → decision (swapObservation k N z) = decision z) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  sorry

theorem database_query_risk (k N : ℕ) (hk : 0 < k)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N)
      (databaseQueryDecision k N rule) + failureBound k N := by
  sorry

end CollinearChallenge
