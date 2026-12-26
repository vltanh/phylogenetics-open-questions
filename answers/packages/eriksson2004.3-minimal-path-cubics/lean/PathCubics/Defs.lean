import Mathlib

/-!
Definitions for the cubic part of the two-state homogeneous path ideal.
`L` is the number of transitions (the source paper has `n = L + 1` nodes).
The formal model is the constant/single-transition part of the published
Hara--Takemura move presentation. No spanning theorem is assumed as an axiom.
-/
namespace PathCubics

abbrev Pair (L t : ℕ) := {p : Fin L × Fin L // p.1 ≤ p.2 ∧ p.1.val + p.2.val = t}

def pairCount (t : ℕ) : ℕ := t / 2 + 1

/-- Actual binary words, with `false` and `true` the two states. -/
def flatWord (L : ℕ) (b : Bool) : List Bool := List.replicate (L + 1) b

def stepWord (L : ℕ) (i : Fin L) : List Bool :=
  List.replicate (L - i.val) true ++ List.replicate (i.val + 1) false

/-- Counts an ordered transition in a word, without initial-state parameters. -/
def countTransition (a b : Bool) (w : List Bool) : ℕ :=
  List.recOn w 0 fun x tail count =>
    match tail with
    | [] => 0
    | y :: _ => (if x = a ∧ y = b then 1 else 0) + count

/-- Monomials on the no-`false → true` face: two constant words and the
`L` genuine words with one `true → false` transition. -/
abbrev Mono (L : ℕ) := ℕ × ℕ × (Fin L →₀ ℕ)

namespace Mono
@[simp] def flat0 {L : ℕ} (u : Mono L) : ℕ := u.1
@[simp] def flat1 {L : ℕ} (u : Mono L) : ℕ := u.2.1
@[simp] def steps {L : ℕ} (u : Mono L) : Fin L →₀ ℕ := u.2.2
end Mono

def weight (L : ℕ) : (Fin L →₀ ℕ) →+ ℕ where
  toFun u := ∑ i, u i * i.val
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

def monoDegree {L : ℕ} (u : Mono L) : ℕ := u.flat0 + u.flat1 + u.steps.degree

def zeroLoops {L : ℕ} (u : Mono L) : ℕ := L * u.flat0 + weight L u.steps

/-- The target transition multidegree is `(L+s,0,2,2L-2-s)`.
The fourth coordinate follows from the common length and is not an assumption. -/
def InFibre (L s : ℕ) (u : Mono L) : Prop :=
  monoDegree u = 3 ∧ u.steps.degree = 2 ∧ zeroLoops u = L + s

noncomputable def leftMono {L s : ℕ} (p : Pair L s) : Mono L :=
  ⟨1, 0, Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1⟩

noncomputable def rightMono {L s : ℕ} (p : Pair L (L + s)) : Mono L :=
  ⟨0, 1, Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1⟩

abbrev Vertex (L s : ℕ) := Pair L s ⊕ Pair L (L + s)

noncomputable def asMono {L s : ℕ} : Vertex L s → Mono L
  | .inl p => leftMono p
  | .inr p => rightMono p

def side {L s : ℕ} : Vertex L s → Bool
  | .inl _ => false
  | .inr _ => true

/-- Two cubic monomials in one fibre differ by a multiple of a relation
of degree at most two exactly when they share a variable (allowing loops). -/
def SharesVariable {L : ℕ} (u v : Mono L) : Prop :=
  (0 < u.flat0 ∧ 0 < v.flat0) ∨ (0 < u.flat1 ∧ 0 < v.flat1) ∨
    ∃ i, 0 < u.steps i ∧ 0 < v.steps i

def QuadraticStep {L s : ℕ} (u v : Vertex L s) : Prop :=
  SharesVariable (asMono u) (asMono v)

def QuadraticConnected {L s : ℕ} : Vertex L s → Vertex L s → Prop :=
  Relation.ReflTransGen QuadraticStep

abbrev Bridge (L s : ℕ) := Pair L s × Pair L (L + s)

/-- Add any selected cubic bridges to the actual quadratic fibre graph. -/
def BridgeStep {L s : ℕ} (S : Finset (Bridge L s)) (u v : Vertex L s) : Prop :=
  QuadraticStep u v ∨ ∃ b ∈ S,
    (u = .inl b.1 ∧ v = .inr b.2) ∨ (u = .inr b.2 ∧ v = .inl b.1)

def Connects {L s : ℕ} (S : Finset (Bridge L s)) : Prop :=
  ∀ u v : Vertex L s, Relation.ReflTransGen (BridgeStep S) u v

def MinimalBridges {L s : ℕ} (S : Finset (Bridge L s)) : Prop :=
  Connects S ∧ ∀ b ∈ S, ¬ Connects (S.erase b)

/-- One index for each transition direction and each independent cubic fibre. -/
abbrev CubicIndex (L : ℕ) := Fin 2 × Fin (L - 1)

/-- A cubic part of a minimal binomial presentation, up to sign: one bridge
in every necessary fibre. Its interpretation is proved via the fibre graph. -/
abbrev CubicPart (L : ℕ) := (q : CubicIndex L) → Bridge L q.2.val

/-- Whether a single indexed fibre has only one possible bridge. -/
def ForcedIndex (L : ℕ) (q : CubicIndex L) : Prop :=
  pairCount q.2.val = 1 ∧ pairCount (L - 2 - q.2.val) = 1

instance (L : ℕ) (q : CubicIndex L) : Decidable (ForcedIndex L q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Symbols for the flat words and the two oriented single-transition words. -/
abbrev Atom (L : ℕ) := Fin 2 ⊕ (Fin 2 × Fin L)

def atomWord (L : ℕ) : Atom L → List Bool
  | .inl i => flatWord L (decide (i.val = 1))
  | .inr (o, i) => if o.val = 0 then stepWord L i else (stepWord L i).reverse

/-- Transition counts, ordered 00,01,10,11, of these actual words. -/
def atomColumn (L : ℕ) : Atom L → Fin 4 → ℕ
  | .inl i => if i.val = 0 then ![L,0,0,0] else ![0,0,0,L]
  | .inr (o,i) => if o.val = 0 then ![i.val,0,1,L-1-i.val]
      else ![i.val,1,0,L-1-i.val]

noncomputable def columnMap (L : ℕ) : (Atom L →₀ ℕ) →+ (Fin 4 → ℕ) where
  toFun u r := ∑ i, u i * atomColumn L i r
  map_zero' := by ext r; simp
  map_add' u v := by ext r; simp [add_mul, Finset.sum_add_distrib]

noncomputable def parameterMap (K : Type*) [CommRing K] (L : ℕ) :
    MvPolynomial (Atom L) K →+* AddMonoidAlgebra K (Fin 4 → ℕ) :=
  AddMonoidAlgebra.mapDomainRingHom K (columnMap L)

noncomputable def pairPolynomial (K : Type*) [CommRing K] {L t : ℕ}
    (o : Fin 2) (p : Pair L t) : MvPolynomial (Atom L) K :=
  MvPolynomial.X (.inr (o,p.1.1)) * MvPolynomial.X (.inr (o,p.1.2))

noncomputable def slide (K : Type*) [CommRing K] {L s : ℕ}
    (o : Fin 2) (b : Bridge L s) : MvPolynomial (Atom L) K :=
  MvPolynomial.X (.inl 0) * pairPolynomial K o b.1 -
    MvPolynomial.X (.inl 1) * pairPolynomial K o b.2

/-- All degree-at-most-two relations of the genuine transition-column map. -/
def LowerRelations (K : Type*) [CommRing K] (L : ℕ) :
    Set (MvPolynomial (Atom L) K) :=
  {f | parameterMap K L f = 0 ∧ f.totalDegree ≤ 2}

/-- The cubic Hara--Takemura presentation, restricted to the symbols used by
slides. The full path presentation uses its own lower relations; the same
replacement proof applies there. The paper states this boundary explicitly. -/
noncomputable def PresentedIdeal (K : Type*) [CommRing K] (L : ℕ) :
    Ideal (MvPolynomial (Atom L) K) :=
  Ideal.span (LowerRelations K L ∪
    {f | ∃ q : CubicIndex L, ∃ b : Bridge L q.2.val, f = slide K q.1 b})

noncomputable def SelectedIdeal (K : Type*) [CommRing K] (L : ℕ)
    (c : CubicPart L) : Ideal (MvPolynomial (Atom L) K) :=
  Ideal.span (LowerRelations K L ∪
    {f | ∃ q : CubicIndex L, f = slide K q.1 (c q)})

/-- The actual full word model; all internal states remain observed. -/
abbrev Word (L : ℕ) := {w : List Bool // w.length = L+1}

def wordColumn {L : ℕ} (w : Word L) : Fin 4 → ℕ :=
  ![countTransition false false w.1, countTransition false true w.1,
    countTransition true false w.1, countTransition true true w.1]

noncomputable def wordColumnMap (L : ℕ) : (Word L →₀ ℕ) →+ (Fin 4 → ℕ) :=
  Finsupp.liftAddHom (fun w =>
    { toFun := fun n : ℕ => n • wordColumn w
      map_zero' := by simp
      map_add' := by intro a b; exact add_nsmul _ _ _ })

noncomputable def fullParameterMap (K : Type*) [CommRing K] (L : ℕ) :
    MvPolynomial (Word L) K →+* AddMonoidAlgebra K (Fin 4 → ℕ) :=
  AddMonoidAlgebra.mapDomainRingHom K (wordColumnMap L)

def atomIntoWord (L : ℕ) (v : Atom L) : Word L :=
  ⟨atomWord L v, by
    cases v with
    | inl i => simp [atomWord,flatWord]
    | inr oi =>
      obtain ⟨o,i⟩ := oi
      have hi := i.isLt
      simp only [atomWord]
      split_ifs <;> simp [stepWord] <;> omega⟩

noncomputable def embedAtoms (K : Type*) [CommRing K] (L : ℕ) :
    MvPolynomial (Atom L) K →ₐ[K] MvPolynomial (Word L) K :=
  MvPolynomial.rename (atomIntoWord L)

def FullLowerRelations (K : Type*) [CommRing K] (L : ℕ) :
    Set (MvPolynomial (Word L) K) :=
  {f | fullParameterMap K L f = 0 ∧ f.totalDegree ≤ 2}

noncomputable def FullPresentedIdeal (K : Type*) [CommRing K] (L : ℕ) :
    Ideal (MvPolynomial (Word L) K) :=
  Ideal.span (FullLowerRelations K L ∪
    {f | ∃ q : CubicIndex L, ∃ b : Bridge L q.2.val,
      f = embedAtoms K L (slide K q.1 b)})

noncomputable def FullSelectedIdeal (K : Type*) [CommRing K] (L : ℕ)
    (c : CubicPart L) : Ideal (MvPolynomial (Word L) K) :=
  Ideal.span (FullLowerRelations K L ∪
    {f | ∃ q : CubicIndex L, f = embedAtoms K L (slide K q.1 (c q))})

/-- Explicit, named external source hypothesis. Hara--Takemura (2011),
Theorem 3.1, supplies it over a field for L>=2. It is neither an axiom nor
claimed to have been re-proved in this package. -/
def HaraTakemuraSpanning (K : Type*) [CommRing K] (L : ℕ) : Prop :=
  RingHom.ker (fullParameterMap K L) = FullPresentedIdeal K L

end PathCubics
