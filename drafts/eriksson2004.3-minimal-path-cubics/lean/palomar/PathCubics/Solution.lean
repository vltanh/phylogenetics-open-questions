import PathCubics.Main

/- Does not import the Challenge. Shared definitions are repeated independently. -/
namespace PathCubicsChallenge

-- BEGIN INDEPENDENT DEFINITIONS

abbrev Pair (L t : ℕ) := {p : Fin L × Fin L // p.1 ≤ p.2 ∧ p.1.val + p.2.val = t}

def pairCount (t : ℕ) : ℕ := t / 2 + 1

/-- Actual binary words, with `false` and `true` the two states. -/
def flatWord (L : ℕ) (b : Bool) : List Bool := List.replicate (L + 1) b

def stepWord (L : ℕ) (i : Fin L) : List Bool :=
  List.replicate (L - i.val) true ++ List.replicate (i.val + 1) false

/-- Counts an ordered transition in a word, without initial-state parameters. -/
def countTransition (a b : Bool) : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = a ∧ y = b then 1 else 0) + countTransition a b (y :: xs)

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

def leftMono {L s : ℕ} (p : Pair L s) : Mono L :=
  ⟨1, 0, Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1⟩

def rightMono {L s : ℕ} (p : Pair L (L + s)) : Mono L :=
  ⟨0, 1, Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1⟩

abbrev Vertex (L s : ℕ) := Pair L s ⊕ Pair L (L + s)

def asMono {L s : ℕ} : Vertex L s → Mono L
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


/-- Expand the two constant multiplicities and all one-transition
multiplicities into exponents on the original binary words. -/
noncomputable def expandMono {L : ℕ} (u : Mono L) : Word L →₀ ℕ :=
  Finsupp.single (atomIntoWord L (.inl 0)) u.flat0 +
  Finsupp.single (atomIntoWord L (.inl 1)) u.flat1 +
  u.steps.mapDomain (fun i => atomIntoWord L (.inr (0,i)))

/-- An actual cubic word monomial of the full transition multidegree
`(L+s,0,2,2L-2-s)`, with all four original transition counts retained. -/
def WordInFibre (L s : ℕ) (u : Word L →₀ ℕ) : Prop :=
  u.degree = 3 ∧ wordColumnMap L u = ![L+s,0,2,2*L-2-s]


def reverseWord {L : ℕ} (w : Word L) : Word L :=
  ⟨w.1.reverse, by simpa using w.2⟩

def reverseCoord : Fin 4 → Fin 4 := ![0,2,1,3]

noncomputable def reverseExponents {L : ℕ} (u : Word L →₀ ℕ) : Word L →₀ ℕ :=
  u.mapDomain reverseWord

def UpWordInFibre (L s : ℕ) (u : Word L →₀ ℕ) : Prop :=
  u.degree = 3 ∧ wordColumnMap L u = ![L+s,2,0,2*L-2-s]

-- END INDEPENDENT DEFINITIONS

/-- Lemma 1: actual word columns; source-reviewed, uncompiled proof draft. -/
theorem stepWord_counts (L : ℕ) (i : Fin L) :
    countTransition false false (stepWord L i) = i.val ∧
    countTransition false true (stepWord L i) = 0 ∧
    countTransition true false (stepWord L i) = 1 ∧
    countTransition true true (stepWord L i) = L-1-i.val := by
  exact PathCubics.stepWord_counts L i

/-- Lemma 1: no-reverse word classification; source-reviewed, uncompiled proof draft. -/
theorem no_up_word_classification (L : ℕ) (w : List Bool)
    (hlen : w.length = L+1) (hup : countTransition false true w = 0) :
    w = flatWord L false ∨ w = flatWord L true ∨ ∃ i : Fin L, w = stepWord L i := by
  exact PathCubics.no_up_word_classification L w hlen hup

/-- Lemma 1: symbols are actual words; source-reviewed, uncompiled proof draft. -/
theorem atomColumn_is_word_counts (L : ℕ) (v : Atom L) :
    atomColumn L v = ![countTransition false false (atomWord L v),
      countTransition false true (atomWord L v),
      countTransition true false (atomWord L v),
      countTransition true true (atomWord L v)] := by
  exact PathCubics.atomColumn_is_word_counts L v

/-- Lemma 1: derive actual word support and statistics; source-reviewed, uncompiled proof draft. -/
theorem zero_up_monomial_expands {L : ℕ} (u : Word L →₀ ℕ)
    (hup : wordColumnMap L u 1 = 0) :
    ∃ v : Mono L, expandMono v = u ∧ monoDegree v = u.degree ∧
      v.steps.degree = wordColumnMap L u 2 ∧
      zeroLoops v = wordColumnMap L u 0 := by
  exact PathCubics.zero_up_monomial_expands u hup

/-- Lemma 1: actual full-word cubic fibre normalization; source-reviewed, uncompiled proof draft. -/
theorem word_fibre_normal_form {L s : ℕ} (u : Word L →₀ ℕ)
    (hu : WordInFibre L s u) :
    (∃ p : Pair L s, u = expandMono (leftMono p)) ∨
    (∃ p : Pair L (L+s), u = expandMono (rightMono p)) := by
  exact PathCubics.word_fibre_normal_form u hu

/-- Lemma 1: full transition columns force cubic degree; source-reviewed, uncompiled proof draft. -/
theorem wordInFibre_iff_columns {L s : ℕ} (hL : 2 ≤ L) (hs : s ≤ L-2)
    (u : Word L →₀ ℕ) :
    WordInFibre L s u ↔ wordColumnMap L u = ![L+s,0,2,2*L-2-s] := by
  exact PathCubics.wordInFibre_iff_columns hL hs u

/-- Lemma 1: no identifications under actual-word expansion; source-reviewed, uncompiled proof draft. -/
theorem expandMono_injective (L : ℕ) : Function.Injective (@expandMono L) := by
  exact PathCubics.expandMono_injective L

/-- Lemma 1: actual-word variable-sharing relation; source-reviewed, uncompiled proof draft. -/
theorem expandMono_shares_iff {L : ℕ} (u v : Mono L) :
    (∃ w : Word L, 0 < expandMono u w ∧ 0 < expandMono v w) ↔
      SharesVariable u v := by
  exact PathCubics.expandMono_shares_iff u v

/-- Lemma 1: every displayed monomial is in the actual fibre; source-reviewed, uncompiled proof draft. -/
theorem expanded_vertex_in_fibre {L s : ℕ} (v : Vertex L s) :
    WordInFibre L s (expandMono (asMono v)) := by
  exact PathCubics.expanded_vertex_in_fibre v

/-- Lemma 1: reversal of actual transition counts; source-reviewed, uncompiled proof draft. -/
theorem count_reverse (a b : Bool) (w : List Bool) :
    countTransition a b w.reverse = countTransition b a w := by
  exact PathCubics.count_reverse a b w

/-- Lemma 1: actual fibre in the other orientation; source-reviewed, uncompiled proof draft. -/
theorem up_word_fibre_normal_form {L s : ℕ} (u : Word L →₀ ℕ)
    (hu : UpWordInFibre L s u) :
    (∃ p : Pair L s, u = reverseExponents (expandMono (leftMono p))) ∨
    (∃ p : Pair L (L+s), u = reverseExponents (expandMono (rightMono p))) := by
  exact PathCubics.up_word_fibre_normal_form u hu

/-- Lemma 1: reversed fibre has no extra degree assumption; source-reviewed, uncompiled proof draft. -/
theorem upWordInFibre_iff_columns {L s : ℕ} (hL : 2 ≤ L) (hs : s ≤ L-2)
    (u : Word L →₀ ℕ) :
    UpWordInFibre L s u ↔ wordColumnMap L u = ![L+s,2,0,2*L-2-s] := by
  exact PathCubics.upWordInFibre_iff_columns hL hs u

/-- Lemma 1: every reversed displayed monomial is valid; source-reviewed, uncompiled proof draft. -/
theorem up_expanded_vertex_in_fibre {L s : ℕ} (v : Vertex L s) :
    UpWordInFibre L s (reverseExponents (expandMono (asMono v))) := by
  exact PathCubics.up_expanded_vertex_in_fibre v

/-- Lemma 1: reversal preserves the actual quadratic graph; source-reviewed, uncompiled proof draft. -/
theorem reverseExponents_shares_iff {L : ℕ} (u v : Word L →₀ ℕ) :
    (∃ w : Word L, 0 < reverseExponents u w ∧ 0 < reverseExponents v w) ↔
      ∃ w : Word L, 0 < u w ∧ 0 < v w := by
  exact PathCubics.reverseExponents_shares_iff u v

/-- Lemma 1: compressed monomial normalization; source-reviewed, uncompiled proof draft. -/
theorem fibre_normal_form {L s : ℕ} (u : Mono L) (hu : InFibre L s u) :
    (∃ p : Pair L s, u = leftMono p) ∨
    (∃ p : Pair L (L+s), u = rightMono p) := by
  exact PathCubics.fibre_normal_form u hu

/-- Lemma 1: unique monomial encoding; source-reviewed, uncompiled proof draft. -/
theorem asMono_injective {L s : ℕ} : Function.Injective (@asMono L s) := by
  exact PathCubics.asMono_injective

/-- Lemma 1: exactly two quadratic components; source-reviewed, uncompiled proof draft. -/
theorem quadraticConnected_iff {L s : ℕ} (u v : Vertex L s) :
    QuadraticConnected u v ↔ side u = side v := by
  exact PathCubics.quadraticConnected_iff u v

/-- Lemma 1: first component size; source-reviewed, uncompiled proof draft. -/
theorem low_card (L s : ℕ) (hs : s < L) :
    Fintype.card (Pair L s) = pairCount s := by
  exact PathCubics.low_card L s hs

/-- Lemma 1: second component size; source-reviewed, uncompiled proof draft. -/
theorem high_card (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Fintype.card (Pair L (L+s)) = pairCount (L-2-s) := by
  exact PathCubics.high_card L s hL hs

/-- Corollary 3: number of bridges in a fibre; source-reviewed, uncompiled proof draft. -/
theorem bridge_card (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L - 2) :
    Fintype.card (Bridge L s) = pairCount s * pairCount (L-2-s) := by
  exact PathCubics.bridge_card L s hL hs

/-- Theorem 2: connectivity criterion; source-reviewed, uncompiled proof draft. -/
theorem connects_iff_nonempty (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L-2)
    (S : Finset (Bridge L s)) : Connects S ↔ S.Nonempty := by
  exact PathCubics.connects_iff_nonempty L s hL hs S

/-- Theorem 2: minimal graph bridges; source-reviewed, uncompiled proof draft. -/
theorem minimalBridges_iff_card_one (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L-2)
    (S : Finset (Bridge L s)) : MinimalBridges S ↔ S.card = 1 := by
  exact PathCubics.minimalBridges_iff_card_one L s hL hs S

/-- Theorem 2: number of indexed fibres; source-reviewed, uncompiled proof draft. -/
theorem cubic_index_card (L : ℕ) : Fintype.card (CubicIndex L) = 2 * (L-1) := by
  exact PathCubics.cubic_index_card L

/-- Corollary 3: all independent bridge choices; source-reviewed, uncompiled proof draft. -/
theorem cubic_part_card_fourth_power (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card (CubicPart L) = (∏ s : Fin (L-1), pairCount s.val) ^ 4 := by
  exact PathCubics.cubic_part_card_fourth_power L hL

/-- Corollary 3: forced bridge indices; source-reviewed, uncompiled proof draft. -/
theorem indispensable_count (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card {q : CubicIndex L // ForcedIndex L q} =
      if L = 2 then 2 else if L = 3 then 4 else if L = 4 then 2 else 0 := by
  exact PathCubics.indispensable_count L hL

/-- Equation (1): genuine quadratic invariants; source-reviewed, uncompiled proof draft. -/
theorem pair_difference_lower (K : Type*) [CommRing K] [Nontrivial K]
    {L t : ℕ} (o : Fin 2) (p q : Pair L t) :
    pairPolynomial K o p - pairPolynomial K o q ∈ LowerRelations K L := by
  exact PathCubics.pair_difference_lower K o p q

/-- Equation (1): polynomial replacement identity; source-reviewed, uncompiled proof draft. -/
theorem slide_reduction (K : Type*) [CommRing K] {L s : ℕ}
    (o : Fin 2) (b c : Bridge L s) :
    slide K o b =
      MvPolynomial.X (.inl 0) * (pairPolynomial K o b.1 - pairPolynomial K o c.1) +
      slide K o c +
      MvPolynomial.X (.inl 1) * (pairPolynomial K o c.2 - pairPolynomial K o b.2) := by
  exact PathCubics.slide_reduction K o b c

/-- Section 2: valid cubic invariants; source-reviewed, uncompiled proof draft. -/
theorem slide_in_kernel (K : Type*) [CommRing K] {L s : ℕ}
    (o : Fin 2) (b : Bridge L s) : parameterMap K L (slide K o b) = 0 := by
  exact PathCubics.slide_in_kernel K o b

/-- Section 2: restricted presentation equality; source-reviewed, uncompiled proof draft. -/
theorem selected_ideal_eq (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) : SelectedIdeal K L c = PresentedIdeal K L := by
  exact PathCubics.selected_ideal_eq K L c

/-- Section 2: restricted presentation lies in kernel; source-reviewed, uncompiled proof draft. -/
theorem presented_ideal_le_kernel (K : Type*) [CommRing K] (L : ℕ) :
    PresentedIdeal K L ≤ RingHom.ker (parameterMap K L) := by
  exact PathCubics.presented_ideal_le_kernel K L

/-- Section 2: commutation with actual word parameterization; source-reviewed, uncompiled proof draft. -/
theorem embed_parameterMap (K : Type*) [CommRing K] (L : ℕ)
    (f : MvPolynomial (Atom L) K) :
    fullParameterMap K L (embedAtoms K L f) = parameterMap K L f := by
  exact PathCubics.embed_parameterMap K L f

/-- Section 2: unconditional full-word presentation equality; source-reviewed, uncompiled proof draft. -/
theorem full_selected_ideal_eq (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) : FullSelectedIdeal K L c = FullPresentedIdeal K L := by
  exact PathCubics.full_selected_ideal_eq K L c

/-- Section 2: explicit published spanning input; source-reviewed, uncompiled proof draft. -/
theorem full_path_selected_eq_kernel (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) (hHT : HaraTakemuraSpanning K L) :
    FullSelectedIdeal K L c = RingHom.ker (fullParameterMap K L) := by
  exact PathCubics.full_path_selected_eq_kernel K L c hHT

end PathCubicsChallenge
