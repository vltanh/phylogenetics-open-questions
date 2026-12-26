-- BEGIN SHARED DEFINITIONS
module

public import Mathlib

@[expose] public section

/-! Finite source laws and the explicit local covariance factor.
All probability statements below are literal finite weighted sums. -/
namespace JointSupport
universe u

open scoped BigOperators
noncomputable section

variable {Ω V Z S C I : Type*}

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

structure Kernel (S : Type*) [Fintype S] where
  entry : S → S → ℝ
  nonneg : ∀ a b, 0 ≤ entry a b
  total : ∀ a, ∑ b, entry a b = 1

def mean [Fintype Ω] (p : Law Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, p.mass x * f x

def covariance [Fintype Ω] (p : Law Ω) (f g : Ω → ℝ) : ℝ :=
  mean p (fun x => f x * g x) - mean p f * mean p g

def delta [DecidableEq S] (a b : S) : ℝ := if a = b then 1 else 0

def marginal [Fintype Ω] [DecidableEq S] (p : Law Ω) (X : Ω → S) (b : S) : ℝ :=
  mean p (fun x => delta (X x) b)

def gram [Fintype Z] (F : I → Z → ℝ) (i j : I) : ℝ :=
  ∑ z, F i z * F j z

def IsStateFactor [Fintype Ω] [Fintype Z] [DecidableEq S]
    (p : Law Ω) (X : V → Ω → S) (F : V → S → Z → ℝ) : Prop :=
  ∀ v w b d, covariance p (fun x => delta (X v x) b)
    (fun x => delta (X w x) d) = ∑ z, F v b z * F w d z

def rootFactor [Fintype S] [DecidableEq S] (p : Law S) (b z : S) : ℝ :=
  Real.sqrt (p.mass z) * (delta z b - p.mass b)

def nextMass [Fintype S] (m : S → ℝ) (P : Kernel S) (b : S) : ℝ :=
  ∑ a, m a * P.entry a b

def innovation [Fintype S] [DecidableEq S] (m : S → ℝ) (P : Kernel S)
    (b : S) (z : S × S) : ℝ :=
  Real.sqrt (m z.1 * P.entry z.1 z.2) * (delta z.2 b - P.entry z.1 b)

def extendLaw [Fintype Ω] [Fintype S] (p : Law Ω) (X : Ω → S)
    (P : Kernel S) : Law (Ω × S) where
  mass x := p.mass x.1 * P.entry (X x.1) x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (P.nonneg _ _)
  total := by
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ?_ p.total
    apply Finset.sum_congr rfl
    intro x _
    change (∑ y, p.mass x * P.entry (X x) y) = p.mass x
    rw [← Finset.mul_sum, P.total, mul_one]

def extendStates (X : V → Ω → S) : V ⊕ Unit → Ω × S → S
  | Sum.inl v, x => X v x.1
  | Sum.inr _, x => x.2

def extendFactor [Fintype Ω] [Fintype S] [DecidableEq S]
    (p : Law Ω) (X : V → Ω → S) (parent : V) (P : Kernel S)
    (F : V → S → Z → ℝ) : V ⊕ Unit → S → Z ⊕ (S × S) → ℝ
  | Sum.inl v, b, Sum.inl z => F v b z
  | Sum.inl _, _, Sum.inr _ => 0
  | Sum.inr _, b, Sum.inl z => ∑ a, P.entry a b * F parent a z
  | Sum.inr _, b, Sum.inr z => innovation (marginal p (X parent)) P b z

def scoreMean [Fintype Ω] (p : Law Ω) (X : I → Ω → S)
    (f : I → S → ℝ) (i : I) : ℝ := mean p (fun x => f i (X i x))

def scoreFactor [Fintype S] (F : I → S → Z → ℝ)
    (f : I → S → ℝ) (i : I) (z : Z) : ℝ := ∑ b, f i b * F i b z

def mixtureLaw [Fintype C] [Fintype Ω] (w : Law C) (p : C → Law Ω) : Law (C × Ω) where
  mass x := w.mass x.1 * (p x.1).mass x.2
  nonneg x := mul_nonneg (w.nonneg _) ((p _).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ?_ w.total
    apply Finset.sum_congr rfl
    intro x _
    change (∑ y, w.mass x * (p x).mass y) = w.mass x
    rw [← Finset.mul_sum, Law.total, mul_one]

def mixtureMean [Fintype C] [Fintype Ω] (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i : I) : ℝ := ∑ c, w.mass c * mean (p c) (f c i)

def mixtureFactor [Fintype C] [Fintype Ω] (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (F : C → I → Z → ℝ) (i : I)
    (z : C × (Z ⊕ Unit)) : ℝ :=
  match z.2 with
  | Sum.inl k => Real.sqrt (w.mass z.1) * F z.1 i k
  | Sum.inr _ => Real.sqrt (w.mass z.1) *
      (mean (p z.1) (f z.1 i) - mixtureMean w p f i)

def productLaw [Fintype Ω] [Fintype S] (p : Law Ω) (q : Law S) : Law (Ω × S) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ?_ p.total
    apply Finset.sum_congr rfl
    intro x _
    change (∑ y, p.mass x * q.mass y) = p.mass x
    rw [← Finset.mul_sum, q.total, mul_one]

def RepSpace (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => RepSpace Ω n × Ω

instance repSpaceFintype [Fintype Ω] : (n : ℕ) → Fintype (RepSpace Ω n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd (RepSpace Ω n) Ω (repSpaceFintype n) inferInstance

def repeatLaw [Fintype Ω] (p : Law Ω) : (n : ℕ) → Law (RepSpace Ω n)
  | 0 => ⟨fun _ => 1, fun _ => by norm_num, by change (∑ _ : PUnit, (1 : ℝ)) = 1; simp⟩
  | n+1 => productLaw (repeatLaw p n) p

def repeatedSum (f : Ω → ℝ) : (n : ℕ) → RepSpace Ω n → ℝ
  | 0, _ => 0
  | n+1, x => repeatedSum f n x.1 + f x.2

def repeatedAverage (f : Ω → ℝ) (n : ℕ) (x : RepSpace Ω n) : ℝ :=
  (1/(n:ℝ)) * repeatedSum f n x

/-- JC fidelity parametrization: 1 is zero change and 0 is complete saturation. -/
def jc (u : ℝ) (a b : Fin 4) : ℝ := (1-u)/4 + u * delta a b

def jcTripleMass (u v w : ℝ) (a b c : Fin 4) : ℝ :=
  jc u 0 a * jc v a b * jc w a c

def jcMismatch (b : Fin 4) : ℝ := 1 - delta b 0

def jcTripleMeanI (u v w : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, jcTripleMass u v w a b c * jcMismatch b

def jcTripleMeanJ (u v w : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, jcTripleMass u v w a b c * jcMismatch c

def jcTripleCross (u v w : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
    jcTripleMass u v w a b c * jcMismatch b * jcMismatch c

def repList (X : Ω → S) : (n : ℕ) → RepSpace Ω n → List S
  | 0, _ => []
  | n+1, x => X x.2 :: repList X n x.1

def historyPart : (n : ℕ) → RepSpace (Ω × S) n → RepSpace Ω n
  | 0, _ => PUnit.unit
  | n+1, x => (historyPart n x.1, x.2.1)

/-- Integrate a statistic of the child multiset, given the parent states. -/
def passEdge [Fintype S] (P : Kernel S) : List S → (Multiset S → ℝ) → ℝ
  | [], f => f 0
  | a :: xs, f => ∑ b, P.entry a b * passEdge P xs (fun z => f (b ::ₘ z))

def hit (d : Ω → Bool) (x : Ω) : ℝ := if d x then 1 else 0

end
end JointSupport
-- END SHARED DEFINITIONS

namespace JointSupportChallenge
open JointSupport
open scoped BigOperators
noncomputable section

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem edge_reorder (P : Kernel S) (xs ys : List S) (h : xs.Perm ys)
    (f : Multiset S → ℝ) :
    passEdge P xs f = passEdge P ys f := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem edge_histogram (p : Law Ω) (X : Ω → S) (P : Kernel S) (n : ℕ)
    (f : RepSpace Ω n → Multiset S → ℝ) :
    mean (repeatLaw (extendLaw p X P) n)
      (fun h => f (historyPart n h) (repList Prod.snd n h)) =
    mean (repeatLaw p n)
      (fun h => passEdge P (repList X n h) (f h)) := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem compressed_step {T : Type*} (p : Law Ω) (X : Ω → S) (P : Kernel S) (n : ℕ)
    (record : RepSpace Ω n → T) (parent : T → Multiset S)
    (run : (T → ℝ) → ℝ)
    (hp : ∀ h, parent (record h) = (repList X n h : Multiset S))
    (hr : ∀ g, run g = mean (repeatLaw p n) (fun h => g (record h)))
    (f : T → Multiset S → ℝ) :
    run (fun t => passEdge P (parent t).toList (f t)) =
    mean (repeatLaw (extendLaw p X P) n)
      (fun h => f (record (historyPart n h)) (repList Prod.snd n h)) := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem support_accuracy (p : Law Ω) (d : Ω → Bool) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (he : 0 < ε) :
    mean (repeatLaw p n) (repeatedAverage (hit d) n) = mean p (hit d) ∧
    mean (repeatLaw p n) (fun x =>
      if ε ≤ |repeatedAverage (hit d) n x - mean p (hit d)| then (1 : ℝ) else 0)
      ≤ 1 / (4 * n * ε^2) := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem extend_old_mean (p : Law Ω) (X : Ω → S) (P : Kernel S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1) = mean p f := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_indicator_mean (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (b : S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1 * delta x.2 b) =
      mean p (fun x => f x * P.entry (X x) b) := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_marginal (p : Law Ω) (X : Ω → S) (P : Kernel S) (b : S) :
    marginal (extendLaw p X P) Prod.snd b = nextMass (marginal p X) P b := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem extend_old_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f g : Ω → ℝ) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => g x.1) =
      covariance p f g := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_cross_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f : Ω → ℝ) (b : S) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => delta x.2 b) =
      ∑ a, P.entry a b * covariance p f (fun x => delta (X x) a) := by
  sorry
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_new_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S) (b d : S) :
    covariance (extendLaw p X P) (fun x => delta x.2 b) (fun x => delta x.2 d) =
      delta b d * nextMass (marginal p X) P b -
        nextMass (marginal p X) P b * nextMass (marginal p X) P d := by
  sorry
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem root_factor (p : Law S) :
    IsStateFactor p (fun (_ : Unit) x => x) (fun _ => rootFactor p) := by
  sorry
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem innovation_gram (m : S → ℝ) (hm : ∀ a, 0 ≤ m a)
    (P : Kernel S) (b d : S) :
    (∑ z : S × S, innovation m P b z * innovation m P d z) =
      delta b d * nextMass m P b - ∑ a, m a * P.entry a b * P.entry a d := by
  sorry
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem extend_factor (p : Law Ω) (X : V → Ω → S) (parent : V) (P : Kernel S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) :
    IsStateFactor (extendLaw p (X parent) P) (extendStates X)
      (extendFactor p X parent P F) := by
  sorry
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem score_factor (p : Law Ω) (X : V → Ω → S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) (f : V → S → ℝ) (v w : V) :
    covariance p (fun x => f v (X v x)) (fun x => f w (X w x)) =
      ∑ z, scoreFactor F f v z * scoreFactor F f w z := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_mean (w : Law C) (p : C → Law Ω) (f : C → Ω → ℝ) :
    mean (mixtureLaw w p) (fun x => f x.1 x.2) =
      ∑ c, w.mass c * mean (p c) (f c) := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_covariance (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      (∑ c, w.mass c * covariance (p c) (f c i) (f c j)) +
      ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
        (mean (p c) (f c j) - mixtureMean w p f j) := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_factor (w : Law C) (p : C → Law Ω) (f : C → I → Ω → ℝ)
    (F : C → I → Z → ℝ)
    (hF : ∀ c i j, covariance (p c) (f c i) (f c j) = ∑ z, F c i z * F c j z)
    (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      ∑ z : C × (Z ⊕ Unit), mixtureFactor w p f F i z * mixtureFactor w p f F j z := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem gram_nonnegative [Fintype I] (F : I → Z → ℝ) (a : I → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (∑ z, F i z * F j z) := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem scaled_gram (F : I → Z → ℝ) (s : I → ℝ) (i j : I) :
    (∑ z, (s i * F i z) * (s j * F j z)) =
      s i * s j * (∑ z, F i z * F j z) := by
  sorry
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem innovation_aggregate [Fintype S] [DecidableEq S]
    (m : S → ℝ) (P : Kernel S) (z : S × S → ℝ) (b : S) :
    (∑ t : S × S, innovation m P b t * z t) =
      (∑ a, Real.sqrt (m a * P.entry a b) * z (a,b)) -
      ∑ a, P.entry a b * (∑ c, Real.sqrt (m a * P.entry a c) * z (a,c)) := by
  sorry
end

section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]
theorem iid_average_mean (p : Law Ω) (f : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    mean (repeatLaw p n) (repeatedAverage f n) = mean p f := by
  sorry
end

section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]
theorem iid_average_covariance (p : Law Ω) (f g : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    covariance (repeatLaw p n) (repeatedAverage f n) (repeatedAverage g n) =
      covariance p f g / (n:ℝ) := by
  sorry
end

section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]
theorem global_class_average_covariance (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i j : I) (n : ℕ) (hn : 0 < n) :
    covariance (mixtureLaw w (fun c => repeatLaw (p c) n))
      (fun x => repeatedAverage (f x.1 i) n x.2)
      (fun x => repeatedAverage (f x.1 j) n x.2) =
      (∑ c, w.mass c * (covariance (p c) (f c i) (f c j) / (n:ℝ))) +
      ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
        (mean (p c) (f c j) - mixtureMean w p f j) := by
  sorry
end

section

theorem jc_stochastic (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ a b, 0 ≤ jc u a b) ∧ (∀ a, ∑ b, jc u a b = 1) := by
  sorry
end

section

theorem jc_semigroup (u v : ℝ) (a b : Fin 4) :
    (∑ c, jc u a c * jc v c b) = jc (u*v) a b := by
  sorry
end

section

theorem jc_triple_total (u v w : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, jcTripleMass u v w a b c) = 1 := by
  sorry
end

section

theorem jc_triplet_covariance (u v w : ℝ) :
    jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w =
      3 * v * w * (1-u) * (1+3*u) / 16 := by
  sorry
end

section

theorem jc_scaled_covariance (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w) /
      ((u*v) * (u*w)) = 3 / 16 * (1/u^2 + 2/u - 3) := by
  sorry
end

section

theorem jc_rate_mixture_means :
    (jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9))/2 = 15/32 ∧
    (jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9))/2 = 7/12 := by
  sorry
end

section

theorem jc_rate_mixture_obstruction :
    (jcTripleCross 1 (1/2) (1/3) + jcTripleCross 1 (1/4) (1/9)) / 2 -
      ((jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9)) / 2) *
      ((jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9)) / 2) = 1/128 := by
  sorry
end

end
end JointSupportChallenge
