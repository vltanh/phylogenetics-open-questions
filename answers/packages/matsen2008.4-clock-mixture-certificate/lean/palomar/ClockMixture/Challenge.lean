import Mathlib

noncomputable section

namespace ClockMixture

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Fin 3 → ℝ

def mix (w x y : ℝ) : ℝ := w*x+(1-w)*y

def mean (w : ℝ) (x y : Vec) : Vec := fun i => mix w (x i) (y i)

def outerMix (w : ℝ) (x y u v : Vec) : Mat :=
  fun i j => mix w (x i*u j) (y i*v j)

/-- Similarity version: a minimum occurs at least twice. -/
def Ultra (a b c : ℝ) : Prop :=
  (a=b ∧ a≤c) ∨ (a=c ∧ a≤b) ∨ (b=c ∧ b≤a)

def UVec (x : Vec) : Prop := Ultra (x 0) (x 1) (x 2)
def Peak0 (x : Vec) : Prop := x 1=x 2 ∧ x 2 < x 0
def Peak1 (x : Vec) : Prop := x 0=x 2 ∧ x 2 < x 1

def score (M : Mat) : ℝ := M 0 0+M 1 1-M 0 1-M 1 0

def Certificate (L R : Vec) (M : Mat) (z : ℝ) : Prop :=
  L 2 < L 0 ∧ L 2 < L 1 ∧ R 2 < R 0 ∧ R 2 < R 1 ∧
  0 < score M ∧ z < L 2 ∧ z < R 2

/-- Left cherry 12 when `left=false`, 13 when `left=true`.
Right cherry 56 when `right=false`, 46 when `right=true`. -/
structure Shape where
  left : Bool
  right : Bool
  deriving DecidableEq

def original0 : Shape := ⟨false,false⟩
def original1 : Shape := ⟨true,true⟩
def crossed0 : Shape := ⟨true,false⟩
def crossed1 : Shape := ⟨false,true⟩

structure Edges where
  pendant : Fin 6 → ℝ
  left : ℝ
  central : ℝ
  right : ℝ

def Positive (p : Edges) : Prop :=
  (∀ i, 0 < p.pendant i ∧ p.pendant i < 1) ∧
  0 < p.left ∧ p.left < 1 ∧ 0 < p.central ∧ p.central < 1 ∧ 0 < p.right ∧ p.right < 1

def leftCut (s : Shape) : Finset (Fin 6) := if s.left then {0,2} else {0,1}
def rightCut (s : Shape) : Finset (Fin 6) := if s.right then {3,5} else {4,5}
def middleCut : Finset (Fin 6) := {0,1,2}

def parity (S T : Finset (Fin 6)) : ℕ := (S∩T).card % 2

/-- CFN Fourier monomial on the nine-edge caterpillar. Its probability interpretation
is used only for even subsets; all pair and four-leaf data subsets are even. -/
def moment (s : Shape) (p : Edges) (S : Finset (Fin 6)) : ℝ :=
  (∏ i ∈ S, p.pendant i) * p.left ^ parity S (leftCut s) *
    p.central ^ parity S middleCut * p.right ^ parity S (rightCut s)

def pair (s : Shape) (p : Edges) (i j : Fin 6) : ℝ := moment s p {i,j}

def leftPair : Fin 3 → Finset (Fin 6) := ![{0,1},{0,2},{1,2}]
def rightPair : Fin 3 → Finset (Fin 6) := ![{4,5},{3,5},{3,4}]
def leftVec (s : Shape) (p : Edges) : Vec := fun i => moment s p (leftPair i)
def rightVec (s : Shape) (p : Edges) : Vec := fun i => moment s p (rightPair i)
def four (s : Shape) (p : Edges) : Mat :=
  fun i j => moment s p (leftPair i ∪ rightPair j)
def cross (s : Shape) (p : Edges) : ℝ := pair s p 0 5

/-- Every molecular-clock CFN tree has this ultrametric similarity property.
Only distinct, increasingly ordered triples are tested. -/
def Clock (s : Shape) (p : Edges) : Prop :=
  ∀ i j k : Fin 6, i < j → j < k → Ultra (pair s p i j) (pair s p i k) (pair s p j k)

/-- Pairwise means, four-point moments and the 1--6 moment of a mixture. -/
def dataL (w : ℝ) (s t : Shape) (p q : Edges) := mean w (leftVec s p) (leftVec t q)
def dataR (w : ℝ) (s t : Shape) (p q : Edges) := mean w (rightVec s p) (rightVec t q)
def dataM (w : ℝ) (s t : Shape) (p q : Edges) : Mat :=
  fun i j => mix w (four s p i j) (four t q i j)
def dataZ (w : ℝ) (s t : Shape) (p q : Edges) := mix w (cross s p) (cross t q)

/-- Strict error margins for the eleven-coordinate certificate. -/
def Margin (e : ℝ) (L R : Vec) (M : Mat) (z : ℝ) : Prop :=
  2*e < L 0-L 2 ∧ 2*e < L 1-L 2 ∧ 2*e < R 0-R 2 ∧ 2*e < R 1-R 2 ∧
  4*e < score M ∧ 2*e < L 2-z ∧ 2*e < R 2-z

def pulse0 (b a : ℝ) : Vec := ![b+a,b,b]
def pulse1 (b a : ℝ) : Vec := ![b,b+a,b]

/-- Five height fidelities for a clock rooted on the common middle edge. -/
def centralEdges (s : Shape) (a b u v h : ℝ) : Edges where
  pendant := ![a, (if s.left then u else a), (if s.left then a else u),
    (if s.right then b else v), (if s.right then v else b), b]
  left := u/a
  central := h^2/(u*v)
  right := v/b

def CentralDomain (a b u v h : ℝ) : Prop :=
  0 < h ∧ h < u ∧ u < a ∧ a < 1 ∧ h < v ∧ v < b ∧ b < 1

end ClockMixture

namespace ClockMixtureChallenge
open ClockMixture

/-- Lemma 5, path factorization. Intentional challenge hole. -/
theorem four_factor (s : Shape) (p : Edges) (i j : Fin 3) :
    four s p i j=leftVec s p i*rightVec s p j := by
  sorry

/-- Lemma 4, peak support. Intentional challenge hole. -/
theorem peak_support {w : ℝ} {x y : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y)
    (h0 : mean w x y 2 < mean w x y 0) (h1 : mean w x y 2 < mean w x y 1) :
    (Peak0 x ∧ Peak1 y) ∨ (Peak1 x ∧ Peak0 y) := by
  sorry

/-- Lemma 5, score identity. Intentional challenge hole. -/
theorem score_factor (w : ℝ) (x y u v : Vec) :
    score (outerMix w x y u v)=
      w*((x 0-x 1)*(u 0-u 1))+(1-w)*((y 0-y 1)*(v 0-v 1)) := by
  sorry

/-- Lemma 5, matching. Intentional challenge hole. -/
theorem matching_of_score {w : ℝ} {x y u v : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y) (hu : UVec u) (hv : UVec v)
    (hL0 : mean w x y 2 < mean w x y 0) (hL1 : mean w x y 2 < mean w x y 1)
    (hR0 : mean w u v 2 < mean w u v 0) (hR1 : mean w u v 2 < mean w u v 1)
    (hs : 0 < score (outerMix w x y u v)) :
    (Peak0 x ∧ Peak1 y ∧ Peak0 u ∧ Peak1 v) ∨
      (Peak1 x ∧ Peak0 y ∧ Peak1 u ∧ Peak0 v) := by
  sorry

/-- Lemma 6. Intentional challenge hole. -/
theorem wrong_quartet {s t a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hst : s < t)
    (hu : Ultra s z a) (he : t*a=z*s) : z=t := by
  sorry

/-- Equations (7) and (8). Intentional challenge hole. -/
theorem crossed_quartets (p : Edges) :
    pair crossed0 p 0 1*pair crossed0 p 2 5 = cross crossed0 p*pair crossed0 p 1 2 ∧
    pair crossed1 p 0 2*pair crossed1 p 1 5 = cross crossed1 p*pair crossed1 p 1 2 ∧
    pair crossed0 p 3 5*pair crossed0 p 0 4 = cross crossed0 p*pair crossed0 p 3 4 ∧
    pair crossed1 p 4 5*pair crossed1 p 0 3 = cross crossed1 p*pair crossed1 p 3 4 := by
  sorry

/-- Theorem 1. Intentional challenge hole. -/
theorem crossed_certificate_impossible {w : ℝ} {p q : Edges}
    (hw : 0 < w) (hw' : w < 1) (hp : Positive p) (hq : Positive q)
    (hcp : Clock crossed0 p) (hcq : Clock crossed1 q) :
    ¬Certificate (dataL w crossed0 crossed1 p q) (dataR w crossed0 crossed1 p q)
      (dataM w crossed0 crossed1 p q) (dataZ w crossed0 crossed1 p q) := by
  sorry

/-- Proposition 7. Intentional challenge hole. -/
theorem source_certificate (w bx ax byLeft ay bu au bv av zx zy : ℝ)
    (hw : 0 < w) (hw' : w < 1) (hax : 0 < ax) (hay : 0 < ay) (hau : 0 < au) (hav : 0 < av)
    (hzxL : zx < bx) (hzyL : zy < byLeft) (hzxR : zx < bu) (hzyR : zy < bv) :
    Certificate (mean w (pulse0 bx ax) (pulse1 byLeft ay))
      (mean w (pulse0 bu au) (pulse1 bv av))
      (outerMix w (pulse0 bx ax) (pulse1 byLeft ay) (pulse0 bu au) (pulse1 bv av))
      (mix w zx zy) := by
  sorry

/-- Theorem 3. Intentional challenge hole. -/
theorem perturbation_stability {e z z' : ℝ} {L R L' R' : Vec} {M M' : Mat}
    (hm : Margin e L R M z)
    (hL : ∀ i, |L' i-L i|≤e) (hR : ∀ i, |R' i-R i|≤e)
    (h00 : |M' 0 0-M 0 0|≤e) (h01 : |M' 0 1-M 0 1|≤e)
    (h10 : |M' 1 0-M 1 0|≤e) (h11 : |M' 1 1-M 1 1|≤e) (hz : |z'-z|≤e) :
    Certificate L' R' M' z' := by
  sorry

/-- Theorem 2, admissibility. Intentional challenge hole. -/
theorem central_positive (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    Positive (centralEdges s a b u v h) := by
  sorry

/-- Theorem 2, concrete model formulas. Intentional challenge hole. -/
theorem central_moments (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    leftVec s (centralEdges s a b u v h)=
      (if s.left then pulse1 (u^2) (a^2-u^2) else pulse0 (u^2) (a^2-u^2)) ∧
    rightVec s (centralEdges s a b u v h)=
      (if s.right then pulse1 (v^2) (b^2-v^2) else pulse0 (v^2) (b^2-v^2)) ∧
    cross s (centralEdges s a b u v h)=h^2 := by
  sorry

/-- Theorem 2. Intentional challenge hole. -/
theorem central_certificate (w a b u v h a' b' u' v' h' : ℝ)
    (hw : 0 < w) (hw' : w < 1) (hd : CentralDomain a b u v h)
    (hd' : CentralDomain a' b' u' v' h') :
    Certificate
      (dataL w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataR w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataM w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataZ w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h')) := by
  sorry

end ClockMixtureChallenge
