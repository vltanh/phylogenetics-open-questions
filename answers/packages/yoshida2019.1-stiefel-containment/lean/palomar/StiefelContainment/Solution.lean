import StiefelContainment.Main

namespace StiefelContainmentChallenge

-- BEGIN SHARED DEFINITIONS
variable {E : Type*} [DecidableEq E]

/-- On a nonempty finite set, every maximum has a distinct maximizer. -/
def NoUniqueMax (I : Finset E) (f : E → ℝ) : Prop :=
  ∀ i ∈ I, ∃ j ∈ I, j ≠ i ∧ f i ≤ f j

/-- The full tropical Grassmann--Plücker relations for a finite rank `r` vector.
Only values of `q` on `r`-subsets enter these relations. -/
def FinitePlucker (r : ℕ) (q : Finset E → ℝ) : Prop :=
  ∀ S J : Finset E, S.card + 1 = r → J.card = r + 1 →
    NoUniqueMax (J \ S) (fun i ↦ q (insert i S) + q (J.erase i))

/-- The standard circuit definition of the finite part of a tropical linear space. -/
def InLinearSpace (r : ℕ) (q : Finset E → ℝ) (x : E → ℝ) : Prop :=
  ∀ J : Finset E, J.card = r + 1 →
    NoUniqueMax J (fun i ↦ q (J.erase i) + x i)

def MinorBound (r : ℕ) (q : Finset E → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ I : Finset E, I.card = r → |q I| ≤ B

/-- A finite substitute for the cocircuit with support `E \ S`. -/
def cofactorPoint (q : Finset E → ℝ) (S : Finset E) (B : ℝ) (i : E) : ℝ :=
  if i ∈ S then -(3 * B + 1) else q (insert i S)

/-- The maximum of three numbers is attained at least twice. -/
def TwoMax (a b c : ℝ) : Prop :=
  a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

/-- The three edge coordinates belonging to a taxon triangle.  An arbitrary
family of these constraints includes ultrametric spaces as a special case. -/
structure Triple (E : Type*) where
  first : E
  second : E
  third : E
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third

def SatisfiesTriple (T : Triple E) (x : E → ℝ) : Prop :=
  TwoMax (x T.first) (x T.second) (x T.third)

def InTripleSpace {K : Type*} (C : K → Triple E) (x : E → ℝ) : Prop :=
  ∀ t, SatisfiesTriple (C t) x

def minorPair (a₀ a₁ b₀ b₁ : ℝ) : ℝ := max (a₀ + b₁) (a₁ + b₀)

def minor2 (u v : E → ℝ) (i j : E) : ℝ := minorPair (u i) (u j) (v i) (v j)

/-- All rank-two circuit inequalities, with the actual two-row tropical minors. -/
def InStiefelLine (u v x : E → ℝ) : Prop :=
  ∀ i j k : E, i ≠ j → i ≠ k → j ≠ k →
    TwoMax (minor2 u v j k + x i) (minor2 u v i k + x j)
      (minor2 u v i j + x k)

/-- The two-term circuit equations of the one-row Stiefel space. -/
def InStiefelPoint (u x : E → ℝ) : Prop :=
  ∀ i j, u j + x i = u i + x j

def EqualTripleMinors (u v : E → ℝ) (T : Triple E) : Prop :=
  minor2 u v T.first T.second = minor2 u v T.first T.third ∧
  minor2 u v T.first T.second = minor2 u v T.second T.third

/-- For ultrametric triples, a shared strict increase is exactly a common
resolved rooted triplet.  Both orientations are included for each pair. -/
def NoCommonIncrease (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : Prop :=
  ¬(a₀ < a₁ ∧ b₀ < b₁) ∧ ¬(a₀ < a₂ ∧ b₀ < b₂) ∧
  ¬(a₁ < a₀ ∧ b₁ < b₀) ∧ ¬(a₁ < a₂ ∧ b₁ < b₂) ∧
  ¬(a₂ < a₀ ∧ b₂ < b₀) ∧ ¬(a₂ < a₁ ∧ b₂ < b₁)

def NoCommonResolvedTriple {K : Type*} (C : K → Triple E) (u v : E → ℝ) : Prop :=
  ∀ t, NoCommonIncrease (u (C t).first) (u (C t).second) (u (C t).third)
    (v (C t).first) (v (C t).second) (v (C t).third)

/-- One of the three strict rooted resolutions is shared by the two triples. -/
def CommonRootedResolution (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : Prop :=
  (a₀ < a₁ ∧ a₁ = a₂ ∧ b₀ < b₁ ∧ b₁ = b₂) ∨
  (a₁ < a₀ ∧ a₀ = a₂ ∧ b₁ < b₀ ∧ b₀ = b₂) ∨
  (a₂ < a₀ ∧ a₀ = a₁ ∧ b₂ < b₀ ∧ b₀ = b₁)

def NoCommonRootedTriple {K : Type*} (C : K → Triple E) (u v : E → ℝ) : Prop :=
  ∀ t, ¬CommonRootedResolution (u (C t).first) (u (C t).second) (u (C t).third)
    (v (C t).first) (v (C t).second) (v (C t).third)

def linePoint (u v : E → ℝ) (i : E) (B : ℝ) (j : E) : ℝ :=
  if j = i then -(3 * B + 1) else minor2 u v i j
-- END SHARED DEFINITIONS

private def asLibraryTriple (T : Triple E) : StiefelContainment.Triple E :=
  ⟨T.first, T.second, T.third, T.first_ne_second, T.first_ne_third, T.second_ne_third⟩

theorem cofactor_in_linear_space {r : ℕ} {q : Finset E → ℝ}
    (hq : FinitePlucker r q) (S : Finset E) (hS : S.card + 1 = r)
    {B : ℝ} (hB : MinorBound r q B) :
    InLinearSpace r q (cofactorPoint q S B) := by
  exact StiefelContainment.cofactor_in_linear_space hq S hS hB

theorem positive_cofactor_obstruction {r : ℕ} {q : Finset E → ℝ}
    (hq : FinitePlucker r q) (S : Finset E) (hS : S.card + 1 = r)
    {B : ℝ} (hB : MinorBound r q B) (T : Triple E)
    (h₁ : T.first ∈ S) (h₂ : T.second ∈ S) (h₃ : T.third ∉ S) :
    (∀ i, 0 < cofactorPoint q S B i + (3 * B + 2)) ∧
    InLinearSpace r q (fun i ↦ cofactorPoint q S B i + (3 * B + 2)) ∧
    cofactorPoint q S B T.first + (3 * B + 2) = 1 ∧
    cofactorPoint q S B T.second + (3 * B + 2) = 1 ∧
    2 ≤ cofactorPoint q S B T.third + (3 * B + 2) ∧
    ¬SatisfiesTriple T (fun i ↦ cofactorPoint q S B i + (3 * B + 2)) := by
  exact StiefelContainment.positive_cofactor_obstruction hq S hS hB (asLibraryTriple T) h₁ h₂ h₃

theorem rank_ge_three_not_contained [Fintype E] {K : Type*}
    (C : K → Triple E) (t : K) {r : ℕ} {q : Finset E → ℝ}
    (hr : 3 ≤ r) (hrE : r ≤ Fintype.card E) (hq : FinitePlucker r q) :
    ∃ x : E → ℝ, InLinearSpace r q x ∧ ¬InTripleSpace C x := by
  exact StiefelContainment.rank_ge_three_not_contained (fun k ↦ asLibraryTriple (C k)) t hr hrE hq

theorem minor_four_point (u v : E → ℝ) (i j k l : E) :
    TwoMax (minor2 u v i j + minor2 u v k l)
      (minor2 u v i k + minor2 u v j l)
      (minor2 u v i l + minor2 u v j k) := by
  exact StiefelContainment.minor_four_point u v i j k l

theorem line_containment_iff_equal_minors [Fintype E] {K : Type*}
    (C : K → Triple E) (u v : E → ℝ) :
    (∀ x, InStiefelLine u v x → InTripleSpace C x) ↔
      ∀ t, EqualTripleMinors u v (C t) := by
  exact StiefelContainment.line_containment_iff_equal_minors (fun k ↦ asLibraryTriple (C k)) u v

theorem line_containment_iff_no_common_rooted_triple [Fintype E] {K : Type*}
    (C : K → Triple E) (u v : E → ℝ)
    (hu : InTripleSpace C u) (hv : InTripleSpace C v) :
    (∀ x, InStiefelLine u v x → InTripleSpace C x) ↔
      NoCommonRootedTriple C u v := by
  exact StiefelContainment.line_containment_iff_no_common_rooted_triple
    (fun k ↦ asLibraryTriple (C k)) u v hu hv

theorem rank_one_iff_translate (u x : E → ℝ) (i₀ : E) :
    InStiefelPoint u x ↔ ∃ c : ℝ, ∀ i, x i = u i + c := by
  exact StiefelContainment.rank_one_iff_translate u x i₀

theorem rank_one_containment {K : Type*} (C : K → Triple E) (u : E → ℝ)
    (hu : InTripleSpace C u) :
    ∀ x, InStiefelPoint u x → InTripleSpace C x := by
  exact StiefelContainment.rank_one_containment (fun k ↦ asLibraryTriple (C k)) u hu

end StiefelContainmentChallenge
