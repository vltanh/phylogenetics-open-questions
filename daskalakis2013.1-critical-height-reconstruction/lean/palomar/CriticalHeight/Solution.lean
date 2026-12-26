import CriticalHeight.Budget
import CriticalHeight.Distortion
import CriticalHeight.ModelCertificate

/-!
Finite probability certificates and the deterministic quantities of the paper.
The probability model is explicit: weights on a finite type, with nonnegative
weights summing to one. These definitions do not assume any desired error bound.
-/

noncomputable section
open scoped Classical

namespace CriticalHeightChallenge

def Law (Ω : Type*) [Fintype Ω] :=
  {weight : Ω → ℝ // (∀ ω, 0 ≤ weight ω) ∧ (∑ ω, weight ω) = 1}

namespace Law

variable {Ω : Type*} [Fintype Ω]

def weight (p : Law Ω) : Ω → ℝ := p.1

theorem nonneg (p : Law Ω) (ω : Ω) : 0 ≤ p.weight ω := p.2.1 ω

theorem total (p : Law Ω) : (∑ ω, p.weight ω) = 1 := p.2.2

end Law

variable {Ω : Type*} [Fintype Ω]

def mean (p : Law Ω) (X : Ω → ℝ) : ℝ := ∑ ω, p.weight ω * X ω

def mass (p : Law Ω) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if A ω then p.weight ω else 0

def moment2 (p : Law Ω) (X : Ω → ℝ) (m : ℝ) : ℝ :=
  mean p (fun ω => (X ω - m) ^ 2)

def variance (p : Law Ω) (X : Ω → ℝ) : ℝ := moment2 p X (mean p X)

def mixtureMass {Η Σ : Type*} [Fintype Η] [Fintype Σ]
    (p : Law Η) (q : Η → Law Σ) (A : Η → Σ → Prop) : ℝ :=
  mean p (fun h => mass (q h) (A h))

def finiteRisk (n B L D H R C s : ℝ) : ℝ :=
  3 * n * D / (B * L) +
  512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 +
  n ^ 2 * B * L / R ^ 2 + C * n ^ 2 / (B * s ^ 2)

def bias (L H R : ℝ) : ℝ := (2 * H + R) / L

def prefixMean (j A ι : ℝ) : ℝ := j + ι * A

def prefixVariance (j A ι : ℝ) : ℝ := 2 * j * A + ι * (A ^ 2 + A)

def criticalGenerator (ι : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (z + ι) * (f (z + 1) - f z) + z * (f (z - 1) - f z)

def correlation (B L : ℝ) {J : Type*} [Fintype J]
    (left right : J → ℝ) : ℝ := (∑ i, left i * right i) / (B * L)

def innerSites {α : Type*} [DecidableEq α] (S : Finset α)
    (position : α → ℝ) (s e H : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s + H < position x ∧ position x ≤ e - H

def outerSites {α : Type*} [DecidableEq α] (S : Finset α)
    (position : α → ℝ) (s e H : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s - H < position x ∧ position x ≤ e + H

def jointBlock {α : Type*} [DecidableEq α] (S : Finset α)
    (left right : α → ℝ) (s e : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s < left x ∧ left x ≤ e ∧ s < right x ∧ right x ≤ e



namespace Law

def unit : Law PUnit := ⟨fun _ => 1, by simp, by simp⟩

def map {Ω Σ : Type*} [Fintype Ω] [Fintype Σ]
    (p : Law Ω) (f : Ω → Σ) : Law Σ := by
  classical
  refine ⟨fun y => ∑ x, if f x = y then p.weight x else 0, ?_, ?_⟩
  · intro y
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact p.nonneg x
    · exact le_rfl
  · rw [Finset.sum_comm]
    simpa using p.total

/-- A finite probability kernel, sampled after its first coordinate. -/
def joint {Ω Σ : Type*} [Fintype Ω] [Fintype Σ]
    (p : Law Ω) (q : Ω → Law Σ) : Law (Ω × Σ) :=
  ⟨fun z => p.weight z.1 * (q z.1).weight z.2,
    by intro z; exact mul_nonneg (p.nonneg _) ((q _).nonneg _),
    by
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Law.total, mul_one]
      exact p.total⟩

def prod {Ω Σ : Type*} [Fintype Ω] [Fintype Σ]
    (p : Law Ω) (q : Law Σ) : Law (Ω × Σ) := joint p (fun _ => q)

/-- A genuine finite independent product law, including heterogeneous spaces. -/
def tensor {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) : Law (∀ i, Ω i) := by
  classical
  refine ⟨fun z => ∏ i, (p i).weight (z i), ?_, ?_⟩
  · intro z
    exact Finset.prod_nonneg fun i _ => (p i).nonneg _
  · have h := Fintype.prod_sum (fun i x => (p i).weight x)
    simpa only [Law.total, Finset.prod_const_one] using h.symm

end Law

/-- States of an ancestor and its two independent descendants. -/
def markovPairLaw {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) : Law (α × (α × α)) :=
  Law.joint π (fun a => Law.prod (left a) (right a))

def pairLeft {α : Type*} (w : α → ℝ) (z : α × (α × α)) : ℝ := w z.2.1
def pairRight {α : Type*} (w : α → ℝ) (z : α × (α × α)) : ℝ := w z.2.2

/-- An unpaired right site is a fresh independent stationary draw. -/
def siteLaw {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (paired : Bool) : Law (α × (α × α)) :=
  markovPairLaw π left (if paired then right else fun _ => π)

universe u

def TensorSpace (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Ω × TensorSpace Ω n

def tensorSpaceFintype (Ω : Type u) [Fintype Ω] : (n : ℕ) → Fintype (TensorSpace Ω n)
  | 0 => inferInstance
  | n + 1 => by
      letI := tensorSpaceFintype Ω n
      exact instFintypeProd Ω (TensorSpace Ω n)

instance {Ω : Type u} [Fintype Ω] (n : ℕ) : Fintype (TensorSpace Ω n) :=
  tensorSpaceFintype Ω n

/-- Site draws are independent; the Boolean records only homology, never states. -/
def blockLaw {Ω : Type u} [Fintype Ω] (site : Bool → Law Ω) :
    (paired : List Bool) → Law (TensorSpace Ω paired.length)
  | [] => Law.unit
  | b :: bs => Law.prod (site b) (blockLaw site bs)

def blockSum {Ω : Type u} (f : Ω → ℝ) : (n : ℕ) → TensorSpace Ω n → ℝ
  | 0, _ => 0
  | n + 1, z => f z.1 + blockSum f n z.2

def sharedCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + sharedCount bs

def blockProduct {α : Type*} (w : α → ℝ) (paired : List Bool)
    (z : TensorSpace (α × (α × α)) paired.length) : ℝ :=
  blockSum (pairLeft w) paired.length z * blockSum (pairRight w) paired.length z

def retainedLaw {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (paired : I → List Bool) :
    Law (∀ i, TensorSpace (α × (α × α)) (paired i).length) :=
  Law.tensor (fun i => blockLaw (siteLaw π left right) (paired i))

def retainedEstimate {α I : Type*} [Fintype I]
    (w : α → ℝ) (paired : I → List Bool) (B L : ℝ)
    (z : ∀ i, TensorSpace (α × (α × α)) (paired i).length) : ℝ :=
  (∑ i, blockProduct w (paired i) (z i)) / (B * L)

def retainedCenter {I : Type*} [Fintype I] (paired : I → List Bool) (q B L : ℝ) : ℝ :=
  (∑ i, q * sharedCount (paired i)) / (B * L)

def forgetAncestorBlock {α : Type*} : (n : ℕ) →
    TensorSpace (α × (α × α)) n → TensorSpace (α × α) n
  | 0, _ => PUnit.unit
  | n + 1, z => (z.1.2, forgetAncestorBlock n z.2)

def observedBlockProduct {α : Type*} (w : α → ℝ) (n : ℕ)
    (z : TensorSpace (α × α) n) : ℝ :=
  blockSum (fun x => w x.1) n z * blockSum (fun x => w x.2) n z

def retainedObservedLaw {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (paired : I → List Bool) :
    Law (∀ i, TensorSpace (α × α) (paired i).length) :=
  Law.map (retainedLaw π left right paired)
    (fun z i => forgetAncestorBlock (paired i).length (z i))

def retainedObservedEstimate {α I : Type*} [Fintype I]
    (w : α → ℝ) (paired : I → List Bool) (B L : ℝ)
    (z : ∀ i, TensorSpace (α × α) (paired i).length) : ℝ :=
  (∑ i, observedBlockProduct w (paired i).length (z i)) / (B * L)



/-- A probability law with possibly infinite support. No finite-support
restriction is imposed on indel family counts or structural histories. -/
def DiscreteLaw (Ω : Type*) :=
  {weight : Ω → ℝ // (∀ ω, 0 ≤ weight ω) ∧ HasSum weight 1}

namespace DiscreteLaw

def weight {Ω : Type*} (p : DiscreteLaw Ω) : Ω → ℝ := p.1

theorem nonneg {Ω : Type*} (p : DiscreteLaw Ω) (ω : Ω) : 0 ≤ p.weight ω := p.2.1 ω

theorem hasSum {Ω : Type*} (p : DiscreteLaw Ω) : HasSum p.weight 1 := p.2.2

theorem summable {Ω : Type*} (p : DiscreteLaw Ω) : Summable p.weight := p.hasSum.summable

theorem total {Ω : Type*} (p : DiscreteLaw Ω) : (∑' ω, p.weight ω) = 1 := p.hasSum.tsum_eq

end DiscreteLaw

def discreteMass {Ω : Type*} (p : DiscreteLaw Ω) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑' ω, if A ω then p.weight ω else 0

/-- Convergence is part of a moment bound, so an undefined divergent real
`tsum` can never be used as a zero second moment. -/
def discreteMomentBound {Ω : Type*} (p : DiscreteLaw Ω) (X : Ω → ℝ) (m V : ℝ) : Prop :=
  ∃ v, HasSum (fun ω => p.weight ω * (X ω - m) ^ 2) v ∧ v ≤ V

def discreteMixtureMass {Η : Type*} {Σ : Η → Type*} [∀ h, Fintype (Σ h)]
    (p : DiscreteLaw Η) (q : ∀ h, Law (Σ h)) (A : ∀ h, Σ h → Prop) : ℝ :=
  ∑' h, p.weight h * mass (q h) (A h)


def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

/- Matching statements proved from the supplied library. -/

theorem finite_chebyshev (p : Law Ω) (X : Ω → ℝ) (m r : ℝ) (hr : 0 < r) :
    mass p (fun ω => r ≤ |X ω - m|) ≤ moment2 p X m / r ^ 2 := by
  exact CriticalHeight.finite_chebyshev p X m r hr

theorem finite_mixture_event_bound {Η Σ : Type*} [Fintype Η] [Fintype Σ]
    (p : Law Η) (q : Η → Law Σ) (good : Η → Prop)
    (A : Η → Σ → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    mixtureMass p q A ≤ mass p (fun h => ¬ good h) + b := by
  exact CriticalHeight.finite_mixture_event_bound p q good A b hb hgood

theorem homology_sandwich {α : Type*} [DecidableEq α]
    (S : Finset α) (position left right : α → ℝ) (s e H : ℝ)
    (Fa Fb : ℝ → ℝ)
    (haBefore : ∀ x ∈ S, ∀ j, position x ≤ j → left x ≤ Fa j)
    (haAfter : ∀ x ∈ S, ∀ j, j < position x → Fa j < left x)
    (hbBefore : ∀ x ∈ S, ∀ j, position x ≤ j → right x ≤ Fb j)
    (hbAfter : ∀ x ∈ S, ∀ j, j < position x → Fb j < right x)
    (ha1 : |Fa (s - H) - (s - H)| ≤ H)
    (ha2 : |Fa (s + H) - (s + H)| ≤ H)
    (ha3 : |Fa (e - H) - (e - H)| ≤ H)
    (ha4 : |Fa (e + H) - (e + H)| ≤ H)
    (hb2 : |Fb (s + H) - (s + H)| ≤ H)
    (hb3 : |Fb (e - H) - (e - H)| ≤ H) :
    innerSites S position s e H ⊆ jointBlock S left right s e ∧
    jointBlock S left right s e ⊆ outerSites S position s e H := by
  exact CriticalHeight.homology_sandwich S position left right s e H Fa Fb haBefore haAfter hbBefore hbAfter ha1 ha2 ha3 ha4 hb2 hb3

theorem homology_card_sandwich {α : Type*} [DecidableEq α]
    (I S O : Finset α) (hIS : I ⊆ S) (hSO : S ⊆ O) :
    (I.card : ℝ) ≤ S.card ∧ (S.card : ℝ) ≤ O.card := by
  exact CriticalHeight.homology_card_sandwich I S O hIS hSO

theorem survival_deviation {Ni S No L H R p : ℝ}
    (hlo : Ni ≤ S) (hhi : S ≤ No) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hH : 0 ≤ H)
    (hNi : |Ni - (L - 2 * H) * p| ≤ R)
    (hNo : |No - (L + 2 * H) * p| ≤ R) :
    |S - L * p| ≤ 2 * H + R := by
  exact CriticalHeight.survival_deviation hlo hhi hp0 hp1 hH hNi hNo

theorem enlarged_intervals_disjoint {s t L H x : ℝ}
    (hgap : s + 2 * L ≤ t) (hH : 2 * H < L)
    (hleft : x ≤ s + L + H) : ¬ t - H < x := by
  exact CriticalHeight.enlarged_intervals_disjoint hgap hH hleft

theorem generator_first (ι z : ℝ) : criticalGenerator ι (fun x => x) z = ι := by
  exact CriticalHeight.generator_first ι z

theorem generator_second (ι z : ℝ) :
    criticalGenerator ι (fun x => x ^ 2) z = 2 * (1 + ι) * z + ι := by
  exact CriticalHeight.generator_second ι z

theorem prefix_variance_bound (j A ι B L D : ℝ)
    (hj : 0 ≤ j) (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hjmax : j ≤ 3 * B * L) (hAD : A ≤ D) (hD : 1 ≤ D)
    (hDBL : D ≤ B * L) :
    prefixVariance j A ι ≤ 8 * B * L * D := by
  exact CriticalHeight.prefix_variance_bound j A ι B L D hj hA hι0 hι1 hjmax hAD hD hDBL

theorem root_prefix_variance_bound (A ι B L D : ℝ)
    (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hAD : A ≤ D) (hD : 1 ≤ D) (hDBL : D ≤ B * L) :
    prefixVariance (8 * B * L) A ι ≤ 18 * B * L * D := by
  exact CriticalHeight.root_prefix_variance_bound A ι B L D hA hι0 hι1 hAD hD hDBL

theorem block_product_variance (p : Law Ω) (X Y : Ω → ℝ) (C L : ℝ)
    (hX : mean p (fun ω => X ω ^ 4) ≤ C * L ^ 2)
    (hY : mean p (fun ω => Y ω ^ 4) ≤ C * L ^ 2) :
    variance p (fun ω => X ω * Y ω) ≤ C * L ^ 2 := by
  exact CriticalHeight.block_product_variance p X Y C L hX hY

theorem centered_sum_moment {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0) :
    moment2 p (fun ω => ∑ j, X j ω) (∑ j, m j) =
      ∑ j, moment2 p (X j) (m j) := by
  exact CriticalHeight.centered_sum_moment p X m hc

theorem average_moment_bound {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ) (B L C : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hcard : (Fintype.card J : ℝ) = B)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0)
    (hv : ∀ j, moment2 p (X j) (m j) ≤ C * L ^ 2) :
    moment2 p (fun ω => (∑ j, X j ω) / (B * L))
      ((∑ j, m j) / (B * L)) ≤ C / B := by
  exact CriticalHeight.average_moment_bound p X m B L C hB hL hcard hc hv

theorem fourth_moment_recurrence (m κ : ℝ) :
    m * κ + 3 * m * (m - 1) + 6 * m + κ =
      (m + 1) * κ + 3 * (m + 1) * m := by
  exact CriticalHeight.fourth_moment_recurrence m κ

theorem fourth_moment_bound (L κ C : ℝ) (hL : 1 ≤ L)
    (hκ : κ ≤ C) (hC : 3 ≤ C) :
    L * κ + 3 * L * (L - 1) ≤ C * L ^ 2 := by
  exact CriticalHeight.fourth_moment_bound L κ C hL hκ hC

theorem average_bias {J : Type*} [Fintype J] (S : J → ℝ)
    (B L p q r : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hcard : (Fintype.card J : ℝ) = B)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hS : ∀ i, |S i - L * p| ≤ r) :
    |(∑ i, q * S i) / (B * L) - p * q| ≤ r / L := by
  exact CriticalHeight.average_bias S B L p q r hB hL hcard hq0 hq1 hr hS

theorem root_tail {Ω V : Type*} [Fintype Ω] [Fintype V]
    (p : Law Ω) (Z : V → Ω → ℝ) (m : V → ℝ)
    (n B L D : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hm : ∀ v, 8 * B * L ≤ m v)
    (hv : ∀ v, moment2 p (Z v) (m v) ≤ 18 * B * L * D) :
    mass p (fun ω => ∃ v, Z v ω < 4 * B * L) ≤ 3 * n * D / (B * L) := by
  exact CriticalHeight.root_tail p Z m n B L D hB hL hD hcard hm hv

theorem endpoint_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m target : E → ℝ)
    (n B L D H : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H)
    (hcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hbias : ∀ e, |m e - target e| ≤ D)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ 8 * B * L * D) :
    mass p (fun ω => ∃ e, H < |X e ω - target e|)
      ≤ 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by
  exact CriticalHeight.endpoint_tail p X m target n B L D H hB hL hD hH hDH hcard hbias hv

theorem survival_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m : E → ℝ)
    (n B L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R)
    (hcard : (Fintype.card E : ℝ) ≤ 2 * n ^ 2 * B)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ L / 2) :
    mass p (fun ω => ∃ e, R < |X e ω - m e|) ≤ n ^ 2 * B * L / R ^ 2 := by
  exact CriticalHeight.survival_tail p X m n B L R hL hR hcard hv

theorem finite_reconstruction_certificate
    {Η Σ V E W P : Type*}
    [Fintype Η] [Fintype Σ] [Fintype V] [Fintype E] [Fintype W] [Fintype P]
    (p : Law Η) (q : Η → Law Σ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (X : Η → P → Σ → ℝ) (xm : Η → P → ℝ) (truth : P → ℝ)
    (n B L D H R C s : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, moment2 p (Z v) (zm v) ≤ 18 * B * L * D)
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, moment2 p (F e) (fm e) ≤ 8 * B * L * D)
    (hnv : ∀ w, moment2 p (N w) (nm w) ≤ L / 2)
    (hxm : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, |xm h j - truth j| ≤ bias L H R)
    (hxv : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, moment2 (q h) (X h j) (xm h j) ≤ C / B) :
    mixtureMass p q (fun h ω =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ finiteRisk n B L D H R C s := by
  exact CriticalHeight.finite_reconstruction_certificate p q Z zm F fm target N nm X xm truth n B L D H R C s hn hB hL hD hH hDH hR hC hs hVcard hEcard hWcard hPcard hzm hzv hfm hfv hnv hxm hxv

theorem four_term_budget (n B L D H R C s δ : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H) (hR : 0 < R) (hs : 0 < s)
    (h0 : 12 * n * D ≤ δ * B * L)
    (h1 : 2048 * n ^ 2 * B ^ 2 * L * D ≤ δ * H ^ 2)
    (h2 : 4 * n ^ 2 * B * L ≤ δ * R ^ 2)
    (h3 : 4 * C * n ^ 2 ≤ δ * B * s ^ 2) :
    finiteRisk n B L D H R C s ≤ δ := by
  exact CriticalHeight.four_term_budget n B L D H R C s δ hB hL hH hR hs h0 h1 h2 h3

theorem floor_radius (ε L : ℝ) (hsize : 32 ≤ ε * L) :
    ε * L / 32 ≤ (⌊ε * L / 16⌋ : ℤ) ∧
    ((⌊ε * L / 16⌋ : ℤ) : ℝ) ≤ ε * L / 16 := by
  exact CriticalHeight.floor_radius ε L hsize

theorem bias_budget (ε L H R : ℝ) (hL : 0 < L)
    (hH : H ≤ ε * L / 16) (hR : R = ε * L / 8) :
    bias L H R + ε / 2 ≤ 3 * ε / 4 := by
  exact CriticalHeight.bias_budget ε L H R hL hH hR

theorem design_budget (n B L D H C ε δ : ℝ)
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hD : 1 ≤ D) (hC : 3 ≤ C)
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hBlo : 16 * C * n ^ 2 ≤ δ * ε ^ 2 * B)
    (hLlo : 2097152 * n ^ 2 * B ^ 2 * D ≤ δ * ε ^ 2 * L)
    (hHlo : ε * L / 32 ≤ H) (hHhi : H ≤ ε * L / 16) :
    finiteRisk n B L D H (ε * L / 8) C (ε / 2) ≤ δ := by
  exact CriticalHeight.design_budget n B L D H C ε δ hn hB hD hC hL hε hε1 hδ hBlo hLlo hHlo hHhi

theorem clip_error (x t ε : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hε : 0 ≤ ε) (h : |x - t| ≤ ε) : |clipUnit x - t| ≤ ε := by
  exact CriticalHeight.clip_error x t ε ht0 ht1 hε h

theorem absolute_to_relative (x y A r : ℝ) (hA : 0 < A)
    (hr0 : 0 < r) (hr1 : r < 1)
    (herr : |x - y| ≤ A * (1 - r) / 2) (hmax : A < max x y) :
    0 < x ∧ 0 < y ∧ r * x < y ∧ r * y < x := by
  exact CriticalHeight.absolute_to_relative x y A r hA hr0 hr1 herr hmax

theorem log_distance_distortion (d y M τ : ℝ) (hτ : 0 < τ)
    (herr : |Real.exp (-d) - y| ≤
      Real.exp (-(M + τ)) * (1 - Real.exp (-τ)) / 2)
    (hshort : d < M + τ ∨ (0 < y ∧ -Real.log y < M + τ)) :
    0 < y ∧ |-Real.log y - d| < τ := by
  exact CriticalHeight.log_distance_distortion d y M τ hτ herr hshort

theorem mean_map {Ω Σ : Type*} [Fintype Ω] [Fintype Σ]
    (p : Law Ω) (f : Ω → Σ) (g : Σ → ℝ) :
    mean (Law.map p f) g = mean p (fun x => g (f x)) := by
  exact CriticalHeight.mean_map p f g

theorem mean_tensor_product {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) :
    mean (Law.tensor p) (fun z => ∏ i, f i (z i)) = ∏ i, mean (p i) (f i) := by
  exact CriticalHeight.mean_tensor_product p f

theorem tensor_centered_cross_zero {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (m : I → ℝ)
    (hm : ∀ i, mean (p i) (f i) = m i) (i j : I) (hij : i ≠ j) :
    mean (Law.tensor p) (fun z => (f i (z i) - m i) * (f j (z j) - m j)) = 0 := by
  exact CriticalHeight.tensor_centered_cross_zero p f m hm i j hij

theorem markov_pair_cross_moment {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb : ℝ)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hsecond : mean π (fun a => w a ^ 2) = 1) :
    mean (markovPairLaw π left right) (fun z => pairLeft w z * pairRight w z) = qa * qb := by
  exact CriticalHeight.markov_pair_cross_moment π left right w qa qb heigenA heigenB hsecond

theorem independent_block_moments {Ω : Type*} [Fintype Ω]
    (site : Bool → Law Ω) (left right : Ω → ℝ) (κ q : ℝ)
    (hl0 : ∀ b, mean (site b) left = 0)
    (hr0 : ∀ b, mean (site b) right = 0)
    (hl2 : ∀ b, mean (site b) (fun x => left x ^ 2) = 1)
    (hr2 : ∀ b, mean (site b) (fun x => right x ^ 2) = 1)
    (hl4 : ∀ b, mean (site b) (fun x => left x ^ 4) = κ)
    (hr4 : ∀ b, mean (site b) (fun x => right x ^ 4) = κ)
    (hlr : ∀ b, mean (site b) (fun x => left x * right x) = if b then q else 0)
    (paired : List Bool) :
    mean (blockLaw site paired) (blockSum left paired.length) = 0 ∧
    mean (blockLaw site paired) (blockSum right paired.length) = 0 ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x =>
      blockSum left paired.length x * blockSum right paired.length x) = q * sharedCount paired := by
  exact CriticalHeight.independent_block_moments site left right κ q hl0 hr0 hl2 hr2 hl4 hr4 hlr paired

theorem markov_block_moments {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ) (paired : List Bool) :
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairLeft w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairRight w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired) (fun x =>
      blockSum (pairLeft w) paired.length x * blockSum (pairRight w) paired.length x) =
        (qa * qb) * sharedCount paired := by
  exact CriticalHeight.markov_block_moments π left right w qa qb κ hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth paired

theorem retained_estimator_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedLaw π left right paired) (retainedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedLaw π left right paired) (retainedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  exact CriticalHeight.retained_estimator_moments π left right w qa qb κ C B L hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth paired hlen hB hcard hL hκ hC

theorem retained_observed_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  exact CriticalHeight.retained_observed_moments π left right w qa qb κ C B L hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth paired hlen hB hcard hL hκ hC

theorem projected_retained_moments {Ω α I : Type*}
    [Fintype Ω] [Fintype α] [Fintype I]
    (state : Law Ω) (π : Law α) (left right : α → Law α)
    (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (read : Ω → ∀ i, TensorSpace (α × α) (paired i).length)
    (hprojection : Law.map state read = retainedObservedLaw π left right paired)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean state (fun z => retainedObservedEstimate w paired B L (read z)) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 state (fun z => retainedObservedEstimate w paired B L (read z))
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  exact CriticalHeight.projected_retained_moments state π left right w qa qb κ C B L hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth paired hlen read hprojection hB hcard hL hκ hC

theorem discrete_chebyshev {Ω : Type*} (p : DiscreteLaw Ω)
    (X : Ω → ℝ) (m r V : ℝ) (hr : 0 < r)
    (hV : discreteMomentBound p X m V) :
    discreteMass p (fun ω => r ≤ |X ω - m|) ≤ V / r ^ 2 := by
  exact CriticalHeight.discrete_chebyshev p X m r V hr hV

theorem discrete_mixture_event_bound {Η : Type*} {Σ : Η → Type*}
    [∀ h, Fintype (Σ h)] (p : DiscreteLaw Η) (q : ∀ h, Law (Σ h))
    (good : Η → Prop) (A : ∀ h, Σ h → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    discreteMixtureMass p q A ≤ discreteMass p (fun h => ¬good h) + b := by
  exact CriticalHeight.discrete_mixture_event_bound p q good A b hb hgood

theorem discrete_root_tail {Ω V : Type*} [Fintype V]
    (p : DiscreteLaw Ω) (Z : V → Ω → ℝ) (m : V → ℝ)
    (n B L D : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hm : ∀ v, 8 * B * L ≤ m v)
    (hv : ∀ v, discreteMomentBound p (Z v) (m v) (18 * B * L * D)) :
    discreteMass p (fun ω => ∃ v, Z v ω < 4 * B * L) ≤ 3 * n * D / (B * L) := by
  exact CriticalHeight.discrete_root_tail p Z m n B L D hB hL hD hcard hm hv

theorem discrete_endpoint_tail {Ω E : Type*} [Fintype E]
    (p : DiscreteLaw Ω) (X : E → Ω → ℝ) (m target : E → ℝ)
    (n B L D H : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H)
    (hcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hbias : ∀ e, |m e - target e| ≤ D)
    (hv : ∀ e, discreteMomentBound p (X e) (m e) (8 * B * L * D)) :
    discreteMass p (fun ω => ∃ e, H < |X e ω - target e|)
      ≤ 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by
  exact CriticalHeight.discrete_endpoint_tail p X m target n B L D H hB hL hD hH hDH hcard hbias hv

theorem discrete_survival_tail {Ω E : Type*} [Fintype E]
    (p : DiscreteLaw Ω) (X : E → Ω → ℝ) (m : E → ℝ)
    (n B L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R)
    (hcard : (Fintype.card E : ℝ) ≤ 2 * n ^ 2 * B)
    (hv : ∀ e, discreteMomentBound p (X e) (m e) (L / 2)) :
    discreteMass p (fun ω => ∃ e, R < |X e ω - m e|) ≤ n ^ 2 * B * L / R ^ 2 := by
  exact CriticalHeight.discrete_survival_tail p X m n B L R hL hR hcard hv

theorem discrete_reconstruction_certificate
    {Η V E W P : Type*} {Σ : Η → Type*}
    [∀ h, Fintype (Σ h)] [Fintype V] [Fintype E] [Fintype W] [Fintype P]
    (p : DiscreteLaw Η) (q : ∀ h, Law (Σ h))
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (X : ∀ h, P → Σ h → ℝ) (xm : Η → P → ℝ) (truth : P → ℝ)
    (n B L D H R C s : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, discreteMomentBound p (Z v) (zm v) (18 * B * L * D))
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, discreteMomentBound p (F e) (fm e) (8 * B * L * D))
    (hnv : ∀ w, discreteMomentBound p (N w) (nm w) (L / 2))
    (hxm : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, |xm h j - truth j| ≤ bias L H R)
    (hxv : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, moment2 (q h) (X h j) (xm h j) ≤ C / B) :
    discreteMixtureMass p q (fun h ω =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ finiteRisk n B L D H R C s := by
  exact CriticalHeight.discrete_reconstruction_certificate p q Z zm F fm target N nm X xm truth n B L D H R C s hn hB hL hD hH hDH hR hC hs hVcard hEcard hWcard hPcard hzm hzv hfm hfv hnv hxm hxv

theorem marked_reconstruction_certificate
    {Η V E W P I α : Type*} {Σ : Η → Type*}
    [∀ h, Fintype (Σ h)] [Fintype V] [Fintype E] [Fintype W]
    [Fintype P] [Fintype I] [Fintype α]
    (p : DiscreteLaw Η) (state : ∀ h, Law (Σ h)) (π : Law α)
    (left right : P → α → Law α) (w : α → ℝ)
    (qa qb survival : P → ℝ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (inside outside : P → I → W)
    (paired : Η → P → I → List Bool)
    (read : ∀ h j, Σ h → ∀ i, TensorSpace (α × α) (paired h j i).length)
    (n B L D H R C s κ : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 3 ≤ C) (hs : 0 < s) (hκ : κ ≤ C)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hIcard : (Fintype.card I : ℝ) = B)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, discreteMomentBound p (Z v) (zm v) (18 * B * L * D))
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, discreteMomentBound p (F e) (fm e) (8 * B * L * D))
    (hnv : ∀ a, discreteMomentBound p (N a) (nm a) (L / 2))
    (hstationaryA : ∀ j b, (∑ a, π.weight a * (left j a).weight b) = π.weight b)
    (hstationaryB : ∀ j b, (∑ a, π.weight a * (right j a).weight b) = π.weight b)
    (heigenA : ∀ j a, mean (left j a) w = qa j * w a)
    (heigenB : ∀ j a, mean (right j a) w = qb j * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (hsurvival : ∀ j, 0 ≤ survival j ∧ survival j ≤ 1)
    (hcorr : ∀ j, 0 ≤ qa j * qb j ∧ qa j * qb j ≤ 1)
    (hlen : ∀ h j i, ((paired h j i).length : ℝ) = L)
    (hinside : ∀ j i, nm (inside j i) = (L - 2 * H) * survival j)
    (houtside : ∀ j i, nm (outside j i) = (L + 2 * H) * survival j)
    (hsandwich : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j i, N (inside j i) h ≤ sharedCount (paired h j i) ∧
        (sharedCount (paired h j i) : ℝ) ≤ N (outside j i) h)
    (hprojection : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j, Law.map (state h) (read h j) =
        retainedObservedLaw π (left j) (right j) (paired h j)) :
    discreteMixtureMass p state (fun h z =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s <
        |retainedObservedEstimate w (paired h j) B L (read h j z) -
          survival j * (qa j * qb j)|)) ≤ finiteRisk n B L D H R C s := by
  exact CriticalHeight.marked_reconstruction_certificate p state π left right w qa qb survival Z zm F fm target N nm inside outside paired read n B L D H R C s κ hn hB hL hD hH hDH hR hC hs hκ hVcard hEcard hWcard hPcard hIcard hzm hzv hfm hfv hnv hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth hsurvival hcorr hlen hinside houtside hsandwich hprojection

end CriticalHeightChallenge
