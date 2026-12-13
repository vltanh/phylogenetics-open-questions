import Mathlib

namespace RepeatedIndel

open scoped BigOperators

abbrev Word := List ℕ

inductive Edit where
  | virtual
  | birth (slot : ℕ) (tokens : Word)
  | death (slot count : ℕ)
  deriving DecidableEq

def applyEdit (word : Word) : Edit → Word
  | .virtual => word
  | .birth i block => word.take i ++ block ++ word.drop i
  | .death i count => word.take i ++ word.drop (i + count)

def newborn : Edit → Word
  | .birth _ block => block
  | _ => []

def positiveTags (w : Word) : Finset ℕ := w.toFinset.erase 0

def forget (wanted : Finset ℕ) (w : Word) : Word :=
  w.map fun label => if label ∈ wanted then label else 0

def TagUnique (w : Word) : Prop := (w.filter (· != 0)).Nodup

structure TreeHistory (vertices : ℕ) where
  root : Fin vertices
  parent : Fin vertices → Option (Fin vertices)
  words : Fin vertices → Word
  events : Fin vertices → List Edit
  observation : Fin vertices → Option Word

def Parent {v : ℕ} (h : TreeHistory v) (u w : Fin v) : Prop :=
  h.parent w = some u

def Descends {v : ℕ} (h : TreeHistory v) : Fin v → Fin v → Prop :=
  Relation.ReflTransGen (Parent h)

noncomputable def demanded {v : ℕ} (h : TreeHistory v) (u : Fin v) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (Descends h u)).biUnion fun w =>
    ((h.observation w).getD []).toFinset

noncomputable def shared {v : ℕ} (h : TreeHistory v) (u : Fin v) : Finset ℕ := by
  classical
  exact (demanded h u).filter fun c =>
    ∃ i j : Fin v, i ≠ j ∧ Parent h u i ∧ Parent h u j ∧
      c ∈ demanded h i ∧ c ∈ demanded h j

def bornOn {v : ℕ} (h : TreeHistory v) (u : Fin v) : Word :=
  (h.events u).flatMap newborn

def allTokens {v : ℕ} (h : TreeHistory v) : Word :=
  h.words h.root ++ (List.ofFn (bornOn h)).flatten

def legalEdit (word : Word) : Edit → Prop
  | .virtual => True
  | .birth i block => i ≤ word.length ∧ block ≠ []
  | .death i count => 0 < count ∧ i + count ≤ word.length

def legalTrace : Word → List Edit → Prop
  | _, [] => True
  | w, e :: es => legalEdit w e ∧ legalTrace (applyEdit w e) es

def historyValid {v : ℕ} (h : TreeHistory v) : Prop :=
  h.parent h.root = none ∧ h.events h.root = [] ∧
  (∀ u, Descends h h.root u) ∧ (allTokens h).Nodup ∧
  (∀ u w, Parent h u w → legalTrace (h.words u) (h.events w) ∧
      (h.events w).foldl applyEdit (h.words u) = h.words w) ∧
  ∀ u, ((h.observation u).isSome = true ↔ ¬ ∃ w, Parent h u w) ∧
      ∀ obs, h.observation u = some obs → obs.Nodup ∧ 0 ∉ obs

def observedToken {v : ℕ} (h : TreeHistory v) (t : ℕ) : Prop :=
  ∃ u obs, h.observation u = some obs ∧ t ∈ h.words u

def realizes {v : ℕ} (h : TreeHistory v) : Prop :=
  ∃ lab : ℕ → ℕ, (∀ u obs, h.observation u = some obs → (h.words u).map lab = obs) ∧
    ∀ t s, observedToken h t → observedToken h s → lab t = lab s → t = s

def fullMarking {v : ℕ} (h : TreeHistory v) (lab : ℕ → ℕ) : Prop :=
  (∀ t, t ∉ allTokens h → lab t = 0) ∧
  (∀ u obs, h.observation u = some obs → (h.words u).map lab = obs) ∧
  (∀ u, TagUnique ((h.words u).map lab) ∧
      shared h u ⊆ positiveTags ((h.words u).map lab)) ∧
  (∀ t ∈ h.words h.root, lab t ≠ 0 → lab t ∈ demanded h h.root) ∧
  ∀ u w, Parent h u w →
      (∀ t ∈ bornOn h w, lab t ≠ 0 → lab t ∈ demanded h w) ∧
      ∀ t ∈ h.words u ++ bornOn h w, lab t ∈ demanded h w → t ∈ h.words w

structure Rates where
  maxSize : ℕ
  insertion : ℕ → ℚ
  deletion : ℕ → ℚ

def sizes (rates : Rates) : Finset ℕ := Finset.Icc 1 rates.maxSize

def physicalExit (rates : Rates) (n : ℕ) : ℚ :=
  ((n + 1 : ℕ) : ℚ) * (∑ s ∈ sizes rates, rates.insertion s) +
    ∑ s ∈ sizes rates, ((n + 1 - s : ℕ) : ℚ) * rates.deletion s

def validRates (rates : Rates) : Prop :=
  ∀ s ∈ sizes rates, 0 ≤ rates.insertion s ∧ 0 ≤ rates.deletion s

def allowedBlock (wanted : Finset ℕ) (before block : Word) : Prop :=
  TagUnique block ∧ positiveTags block ⊆ wanted \ positiveTags before

noncomputable def blockWords (wanted : Finset ℕ) (s : ℕ) : Finset Word :=
  ((Finset.univ : Finset (Fin s → Fin ((insert 0 wanted).card))).image fun f =>
    List.ofFn fun i => ((insert 0 wanted).sort (· ≤ ·))[((f i).val)]!)

noncomputable def clockEntry (rates : Rates) (cap : ℕ) (wanted : Finset ℕ) (Ω : ℚ)
    (insMark delMark : ℚ) (u w : Word) : ℚ := by
  classical
  exact if Ω = 0 then (if u = w then 1 else 0) else
    (if u = w then 1 - physicalExit rates u.length / Ω else 0) +
    (∑ s ∈ sizes rates, ∑ i ∈ Finset.range (u.length + 1),
      ∑ block ∈ blockWords wanted s,
        if u.length + s ≤ cap ∧ allowedBlock wanted u block ∧
          applyEdit u (.birth i block) = w then insMark * rates.insertion s / Ω else 0) +
    (∑ s ∈ sizes rates, ∑ i ∈ Finset.range (u.length + 1 - s),
      if Disjoint ((u.drop i).take s).toFinset wanted ∧
        applyEdit u (.death i s) = w then delMark * rates.deletion s / Ω else 0)

def uniformizedStep (states : Finset Word) (K : Word → Word → ℚ)
    (f : Word → ℚ) (u : Word) : ℚ :=
  ∑ w ∈ states, K u w * f w

def backwardPower (states : Finset Word) (K : Word → Word → ℚ) :
    ℕ → (Word → ℚ) → Word → ℚ
  | 0, f => f
  | n + 1, f => uniformizedStep states K (backwardPower states K n f)

noncomputable def poissonBracket (states : Finset Word) (K : Word → Word → ℚ)
    (x : ℝ) (M : ℕ) (f : Word → ℚ) (u : Word) : ℝ :=
  Real.exp (-x) * ∑ n ∈ Finset.range (M + 1),
      x^n / (n.factorial : ℝ) * (backwardPower states K n f u : ℝ)

def negativeBinomialTail (a limit : ℕ) (p : ℚ) : ℚ :=
  1 - p^a * ∑ j ∈ Finset.range (limit + 1),
      ((a + j - 1).choose j : ℚ) * (1 - p)^j

def missingFraction (L δ : ℚ) : ℚ := δ / (L + δ)

end RepeatedIndel
