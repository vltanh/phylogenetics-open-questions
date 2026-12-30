module

public import JointSupport.Main

@[expose] public section

/-! The library supplies the proofs of the Challenge statements.
-/
namespace JointSupportChallenge
open JointSupport
open scoped BigOperators
noncomputable section

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem edge_reorder (P : Kernel S) (xs ys : List S) (h : xs.Perm ys)
    (f : Multiset S → ℝ) :
    passEdge P xs f = passEdge P ys f := by
  exact JointSupport.edge_reorder P xs ys h f
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem edge_histogram (p : Law Ω) (X : Ω → S) (P : Kernel S) (n : ℕ)
    (f : RepSpace Ω n → Multiset S → ℝ) :
    mean (repeatLaw (extendLaw p X P) n)
      (fun h => f (historyPart n h) (repList Prod.snd n h)) =
    mean (repeatLaw p n)
      (fun h => passEdge P (repList X n h) (f h)) := by
  exact JointSupport.edge_histogram p X P n f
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
  exact JointSupport.compressed_step p X P n record parent run hp hr f
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem support_accuracy (p : Law Ω) (d : Ω → Bool) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (he : 0 < ε) :
    mean (repeatLaw p n) (repeatedAverage (hit d) n) = mean p (hit d) ∧
    mean (repeatLaw p n) (fun x =>
      if ε ≤ |repeatedAverage (hit d) n x - mean p (hit d)| then (1 : ℝ) else 0)
      ≤ 1 / (4 * n * ε^2) := by
  exact JointSupport.support_accuracy p d n hn ε he
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem extend_old_mean (p : Law Ω) (X : Ω → S) (P : Kernel S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1) = mean p f := by
  exact JointSupport.extend_old_mean p X P f
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_indicator_mean (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (b : S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1 * delta x.2 b) =
      mean p (fun x => f x * P.entry (X x) b) := by
  exact JointSupport.extend_indicator_mean p X P b f
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_marginal (p : Law Ω) (X : Ω → S) (P : Kernel S) (b : S) :
    marginal (extendLaw p X P) Prod.snd b = nextMass (marginal p X) P b := by
  exact JointSupport.extend_marginal p X P b
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]
theorem extend_old_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f g : Ω → ℝ) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => g x.1) =
      covariance p f g := by
  exact JointSupport.extend_old_covariance p X P f g
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_cross_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f : Ω → ℝ) (b : S) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => delta x.2 b) =
      ∑ a, P.entry a b * covariance p f (fun x => delta (X x) a) := by
  exact JointSupport.extend_cross_covariance p X P f b
end

section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
theorem extend_new_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S) (b d : S) :
    covariance (extendLaw p X P) (fun x => delta x.2 b) (fun x => delta x.2 d) =
      delta b d * nextMass (marginal p X) P b -
        nextMass (marginal p X) P b * nextMass (marginal p X) P d := by
  exact JointSupport.extend_new_covariance p X P b d
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem root_factor (p : Law S) :
    IsStateFactor p (fun (_ : Unit) x => x) (fun _ => rootFactor p) := by
  exact JointSupport.root_factor p
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem innovation_gram (m : S → ℝ) (hm : ∀ a, 0 ≤ m a)
    (P : Kernel S) (b d : S) :
    (∑ z : S × S, innovation m P b z * innovation m P d z) =
      delta b d * nextMass m P b - ∑ a, m a * P.entry a b * P.entry a d := by
  exact JointSupport.innovation_gram m hm P b d
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem extend_factor (p : Law Ω) (X : V → Ω → S) (parent : V) (P : Kernel S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) :
    IsStateFactor (extendLaw p (X parent) P) (extendStates X)
      (extendFactor p X parent P F) := by
  exact JointSupport.extend_factor p X parent P F hF
end

section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]
theorem score_factor (p : Law Ω) (X : V → Ω → S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) (f : V → S → ℝ) (v w : V) :
    covariance p (fun x => f v (X v x)) (fun x => f w (X w x)) =
      ∑ z, scoreFactor F f v z * scoreFactor F f w z := by
  exact JointSupport.score_factor p X F hF f v w
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_mean (w : Law C) (p : C → Law Ω) (f : C → Ω → ℝ) :
    mean (mixtureLaw w p) (fun x => f x.1 x.2) =
      ∑ c, w.mass c * mean (p c) (f c) := by
  exact JointSupport.mixture_mean w p f
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_covariance (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      (∑ c, w.mass c * covariance (p c) (f c i) (f c j)) +
      ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
        (mean (p c) (f c j) - mixtureMean w p f j) := by
  exact JointSupport.mixture_covariance w p f i j
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem mixture_factor (w : Law C) (p : C → Law Ω) (f : C → I → Ω → ℝ)
    (F : C → I → Z → ℝ)
    (hF : ∀ c i j, covariance (p c) (f c i) (f c j) = ∑ z, F c i z * F c j z)
    (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      ∑ z : C × (Z ⊕ Unit), mixtureFactor w p f F i z * mixtureFactor w p f F j z := by
  exact JointSupport.mixture_factor w p f F hF i j
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem gram_nonnegative [Fintype I] (F : I → Z → ℝ) (a : I → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (∑ z, F i z * F j z) := by
  exact JointSupport.gram_nonnegative F a
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem scaled_gram (F : I → Z → ℝ) (s : I → ℝ) (i j : I) :
    (∑ z, (s i * F i z) * (s j * F j z)) =
      s i * s j * (∑ z, F i z * F j z) := by
  exact JointSupport.scaled_gram F s i j
end

section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
theorem innovation_aggregate [Fintype S] [DecidableEq S]
    (m : S → ℝ) (P : Kernel S) (z : S × S → ℝ) (b : S) :
    (∑ t : S × S, innovation m P b t * z t) =
      (∑ a, Real.sqrt (m a * P.entry a b) * z (a,b)) -
      ∑ a, P.entry a b * (∑ c, Real.sqrt (m a * P.entry a c) * z (a,c)) := by
  exact JointSupport.innovation_aggregate m P z b
end

section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]
theorem iid_average_mean (p : Law Ω) (f : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    mean (repeatLaw p n) (repeatedAverage f n) = mean p f := by
  exact JointSupport.iid_average_mean p f n hn
end

section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]
theorem iid_average_covariance (p : Law Ω) (f g : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    covariance (repeatLaw p n) (repeatedAverage f n) (repeatedAverage g n) =
      covariance p f g / (n:ℝ) := by
  exact JointSupport.iid_average_covariance p f g n hn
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
  exact JointSupport.global_class_average_covariance w p f i j n hn
end

section

theorem jc_stochastic (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ a b, 0 ≤ jc u a b) ∧ (∀ a, ∑ b, jc u a b = 1) := by
  exact JointSupport.jc_stochastic u hu0 hu1
end

section

theorem jc_semigroup (u v : ℝ) (a b : Fin 4) :
    (∑ c, jc u a c * jc v c b) = jc (u*v) a b := by
  exact JointSupport.jc_semigroup u v a b
end

section

theorem jc_triple_total (u v w : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, jcTripleMass u v w a b c) = 1 := by
  exact JointSupport.jc_triple_total u v w
end

section

theorem jc_triplet_covariance (u v w : ℝ) :
    jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w =
      3 * v * w * (1-u) * (1+3*u) / 16 := by
  exact JointSupport.jc_triplet_covariance u v w
end

section

theorem jc_scaled_covariance (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w) /
      ((u*v) * (u*w)) = 3 / 16 * (1/u^2 + 2/u - 3) := by
  exact JointSupport.jc_scaled_covariance u v w hu hv hw
end

section

theorem jc_rate_mixture_means :
    (jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9))/2 = 15/32 ∧
    (jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9))/2 = 7/12 := by
  exact JointSupport.jc_rate_mixture_means
end

section

theorem jc_rate_mixture_obstruction :
    (jcTripleCross 1 (1/2) (1/3) + jcTripleCross 1 (1/4) (1/9)) / 2 -
      ((jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9)) / 2) *
      ((jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9)) / 2) = 1/128 := by
  exact JointSupport.jc_rate_mixture_obstruction
end

end
end JointSupportChallenge
