import Mathlib

set_option autoImplicit false

noncomputable section

namespace CorrelatedConcordance

/-! Coefficient arrays are in increasing degree order. Trailing zeros are allowed.
The scalar field is real, but all definitions used by the reference calculator
specialize to exact rational arithmetic. -/

def weight : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: p, f => a * f 0 + weight p (fun k => f (k + 1))

def padd : List ℝ → List ℝ → List ℝ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def scale (a : ℝ) (p : List ℝ) : List ℝ := p.map (a * ·)

def pmul : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: p, q => padd (scale a q) (0 :: pmul p q)

def tiltAt : List ℝ → (ℕ → ℝ) → ℕ → List ℝ
  | [], _, _ => []
  | a :: p, t, n => (a * t n) :: tiltAt p t (n + 1)

def tilt (p : List ℝ) (t : ℕ → ℝ) : List ℝ := tiltAt p t 0

def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rising a n * (a + n)

abbrev Factor := ℝ × ℝ

/-- Enumerate actual copy/refresh choices: first coordinate is a copy weight,
second is the weight of one new Dirichlet draw. -/
def choices : List Factor → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | (a, b) :: fs, f => a * choices fs f + b * choices fs (fun k => f (k + 1))

def choicePoly : List Factor → List ℝ
  | [] => [1]
  | (a, b) :: fs => padd (scale a (choicePoly fs)) (0 :: scale b (choicePoly fs))

structure Block where
  alpha : ℝ
  factors : List Factor

/-- A sum over every actual refresh mask, grouped by the destination tree.
The rising factorial is applied after counting that tree's refreshes. -/
def blockHistories : List Block → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | b :: bs, f => choices b.factors (fun k =>
      rising b.alpha k * blockHistories bs (fun j => f (k + j)))

def compiled : List Block → List ℝ
  | [] => [1]
  | b :: bs => pmul (tilt (choicePoly b.factors) (rising b.alpha)) (compiled bs)

def evidence (bs : List Block) (A : ℝ) : ℝ :=
  blockHistories bs (fun n => 1 / rising A n)

def jointHistories (cs ds : List Block) (h : ℕ → ℕ → ℝ) : ℝ :=
  blockHistories cs (fun a => blockHistories ds (fun b => h a b))

def betaMoment (a b : ℝ) (p q : ℕ) : ℝ :=
  rising a p * rising b q / rising (a + b) (p + q)

/-- Unnormalized clade mixed moment, expressed as the actual refresh-mask sum.
The classical Dirichlet/Beta integral formulas justify the probability
interpretation; this project proves the finite summation identities. -/
def cladeMoment (cs ds : List Block) (ac ad : ℝ) (p q : ℕ) : ℝ :=
  jointHistories cs ds (fun a b =>
    betaMoment (ac + a) (ad + b) p q / rising (ac + ad) (a + b))

structure TaggedFactor (ι : Type*) where
  tag : ι
  copyWeight : ℝ
  drawWeight : ℝ

def inc {ι : Type*} [DecidableEq ι] (c : ι → ℕ) (i : ι) : ι → ℕ :=
  Function.update c i (c i + 1)

def historyStep {ι : Type*} [DecidableEq ι] (f : TaggedFactor ι)
    (h : (ι → ℕ) → ℝ) (c : ι → ℕ) : ℝ :=
  f.copyWeight * h c + f.drawWeight * h (inc c f.tag)

/-- Chronological refresh-mask sum, for any terminal function of the entire
vector of per-tree refresh counts. -/
def histories {ι : Type*} [DecidableEq ι] (fs : List (TaggedFactor ι))
    (h : (ι → ℕ) → ℝ) : (ι → ℕ) → ℝ := fs.foldr historyStep h

def forcedBlock (a : ℝ) (n : ℕ) : Block := ⟨a, List.replicate n (0, 1)⟩

def average {ι : Type*} [Fintype ι] (π : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, π i * f i

def refreshAction {ι : Type*} [Fintype ι] (π : ι → ℝ) (r : ℝ)
    (f : ι → ℝ) (i : ι) : ℝ := r * f i + (1 - r) * average π f

/-- Coefficient-work budget, with one unit a constant-size multiply/add block. -/
def budget : List ℕ → ℕ
  | [] => 0
  | d :: ds => (d + 1)^2 + (d + 1) * ((ds.map (· + 1)).sum) + budget ds

def consCount (n : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => c k

def shiftTag (f : TaggedFactor ℕ) : TaggedFactor ℕ :=
  ⟨f.tag + 1, f.copyWeight, f.drawWeight⟩

def atZero (f : Factor) : TaggedFactor ℕ := ⟨0, f.1, f.2⟩

/-- The explicitly flattened sequence of tagged factors, one group per tree. -/
def groupedTagged : List Block → List (TaggedFactor ℕ)
  | [] => []
  | b :: bs => b.factors.map atZero ++ (groupedTagged bs).map shiftTag

/-- Product of Dirichlet rising factors, applied to the full count vector and a
terminal function of its total. The total-concentration denominator is supplied
as f(n)=1/(A)_n, not absorbed into any transition. -/
def terminal : List Block → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | [], f, _ => f 0
  | b :: bs, f, c => rising b.alpha (c 0) *
      terminal bs (fun k => f (c 0 + k)) (fun k => c (k + 1))

def numerator : List Block → (ℕ → ℕ) → ℝ
  | [], _ => 1
  | b :: bs, c => rising b.alpha (c 0) * numerator bs (fun k => c (k + 1))

def totalCount : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, c => c 0 + totalCount n (fun k => c (k + 1))

def NonnegativeCoeffs (p : List ℝ) : Prop := ∀ x ∈ p, 0 ≤ x

def ValidBlock (b : Block) : Prop :=
  0 < b.alpha ∧ ∀ f ∈ b.factors, 0 ≤ f.1 ∧ 0 ≤ f.2

def coeff : List ℝ → ℕ → ℝ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, n + 1 => coeff p n

def cladeWeight (cs ds : List Block) (A Z : ℝ) (a b : ℕ) : ℝ :=
  coeff (compiled cs) a * coeff (compiled ds) b / rising A (a + b) / Z

/-- Counts the actual scalar multiplications and additions in pmul. -/
def pmulOps : List ℝ → List ℝ → ℕ
  | [], _ => 0
  | _ :: p, q => q.length + min q.length (1 + (pmul p q).length) + pmulOps p q

/-- Counts actual arithmetic in choicePoly, reusing the recursively computed
array once for both scaled copies. -/
def choiceOps : List Factor → ℕ
  | [] => 0
  | _ :: fs => 3 * (choicePoly fs).length + choiceOps fs

/-- Includes column construction, rising-factor generation/tilting (bounded by
three operations per coefficient), and actual dense convolution arithmetic. -/
def compiledOps : List Block → ℕ
  | [] => 0
  | b :: bs => choiceOps b.factors + 3 * (choicePoly b.factors).length +
      pmulOps (tilt (choicePoly b.factors) (rising b.alpha)) (compiled bs) + compiledOps bs

def degrees (bs : List Block) : List ℕ := bs.map (fun b => b.factors.length)

end CorrelatedConcordance

namespace CorrelatedConcordanceChallenge

open CorrelatedConcordance

theorem histories_permutation {ι : Type*} [DecidableEq ι]
    {fs gs : List (TaggedFactor ι)} (hp : fs.Perm gs) (h : (ι → ℕ) → ℝ) :
    histories fs h = histories gs h := by
  sorry

theorem terminal_product (bs : List Block) (f : ℕ → ℝ) (c : ℕ → ℕ) :
    terminal bs f c = numerator bs c * f (totalCount bs.length c) := by
  sorry

theorem grouped_histories_bridge (bs : List Block) (f : ℕ → ℝ) :
    histories (groupedTagged bs) (terminal bs f) (fun _ => 0) =
      blockHistories bs f := by
  sorry

theorem chronological_compression (fs : List (TaggedFactor ℕ)) (bs : List Block)
    (hgroup : fs.Perm (groupedTagged bs)) (A : ℝ) :
    histories fs (fun c => numerator bs c / rising A (totalCount bs.length c))
        (fun _ => 0) = weight (compiled bs) (fun n => 1 / rising A n) := by
  sorry

theorem choices_compression (fs : List Factor) (f : ℕ → ℝ) :
    choices fs f = weight (choicePoly fs) f := by
  sorry

theorem block_histories_compression (bs : List Block) (f : ℕ → ℝ) :
    blockHistories bs f = weight (compiled bs) f := by
  sorry

theorem evidence_compression (bs : List Block) (A : ℝ) :
    evidence bs A = weight (compiled bs) (fun n => 1 / rising A n) := by
  sorry

theorem joint_compression (cs ds : List Block) (h : ℕ → ℕ → ℝ) :
    jointHistories cs ds h =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b => h a b)) := by
  sorry

theorem clade_moment_compression (cs ds : List Block) (ac ad : ℝ) (p q : ℕ) :
    cladeMoment cs ds ac ad p q =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b =>
        betaMoment (ac + a) (ad + b) p q / rising (ac + ad) (a + b))) := by
  sorry

theorem rising_add (a : ℝ) (n m : ℕ) :
    rising a (n + m) = rising a n * rising (a + n) m := by
  sorry

theorem clade_zero_moment (cs ds : List Block) (ac ad : ℝ) :
    cladeMoment cs ds ac ad 0 0 =
      jointHistories cs ds (fun a b => 1 / rising (ac + ad) (a + b)) := by
  sorry

theorem compiled_nonnegative (bs : List Block) (h : ∀ b ∈ bs, ValidBlock b) :
    NonnegativeCoeffs (compiled bs) := by
  sorry

theorem clade_weight_nonnegative (cs ds : List Block)
    (hc : ∀ b ∈ cs, ValidBlock b) (hd : ∀ b ∈ ds, ValidBlock b)
    (A Z : ℝ) (hA : 0 < A) (hZ : 0 < Z) (a b : ℕ) :
    0 ≤ cladeWeight cs ds A Z a b := by
  sorry

theorem clade_weights_sum (cs ds : List Block) (A : ℝ)
    (hZ : jointHistories cs ds (fun a b => 1 / rising A (a + b)) ≠ 0) :
    let Z := jointHistories cs ds (fun a b => 1 / rising A (a + b))
    ∑ a ∈ Finset.range (compiled cs).length,
      ∑ b ∈ Finset.range (compiled ds).length, cladeWeight cs ds A Z a b = 1 := by
  sorry

theorem independent_evidence (ns : List (ℝ × ℕ)) (A : ℝ) :
    evidence (ns.map (fun b => forcedBlock b.1 b.2)) A =
      (ns.map (fun b => rising b.1 b.2)).prod /
        rising A ((ns.map Prod.snd).sum) := by
  sorry

theorem refresh_semigroup {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r s : ℝ) (f : ι → ℝ) :
    refreshAction π r (refreshAction π s f) = refreshAction π (r * s) f := by
  sorry

theorem average_refresh {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r : ℝ) (f : ι → ℝ) :
    average π (refreshAction π r f) = average π f := by
  sorry

theorem refresh_clade_covariance (q r : ℝ) :
    q * (r + (1 - r) * q) - q ^ 2 = r * q * (1 - q) := by
  sorry

theorem integrated_clade_covariance (q A r : ℝ) (hA : A + 1 ≠ 0) :
    r * q + (1 - r) * (q ^ 2 + q * (1 - q) / (A + 1)) - q ^ 2 =
      q * (1 - q) * (1 + A * r) / (A + 1) := by
  sorry

theorem choicePoly_length (fs : List Factor) :
    (choicePoly fs).length = fs.length + 1 := by
  sorry

theorem compiled_length (bs : List Block) :
    (compiled bs).length = (degrees bs).sum + 1 := by
  sorry

theorem pmul_ops_bound (p q : List ℝ) : pmulOps p q ≤ 2 * p.length * q.length := by
  sorry

theorem compiled_ops_bound (bs : List Block) :
    compiledOps bs ≤ 8 * (((degrees bs).map (· + 1)).sum)^2 := by
  sorry

theorem compiled_ops_quadratic (bs : List Block)
    (h : ∀ b ∈ bs, 1 ≤ b.factors.length) :
    compiledOps bs ≤ 32 * (degrees bs).sum^2 := by
  sorry

end CorrelatedConcordanceChallenge
