module

public import SweepTracts.Comparison
public import SweepTracts.Fixation
public import SweepTracts.Overlay
public import SweepTracts.Reversal
public import SweepTracts.Upper
public import SweepTracts.Infinite
public import SweepTracts.Lumping
public import SweepTracts.Stopping
public import SweepTracts.CountMixture

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace SweepTractsChallenge
open SweepTracts
open MeasureTheory Filter Topology
open scoped BigOperators

theorem jump_reversible {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) :
    reversible (productLaw w) (jump w) := by
  exact SweepTracts.jump_reversible w hw

theorem reset_mass {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (t : ℝ) (x : I → A) :
    ∑ y, reset w t x y = 1 := by
  exact SweepTracts.reset_mass w hw t x

theorem reset_reversible {I A : Type*} [Fintype I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (t : ℝ) (ht : 0 ≤ t) :
    reversible (productLaw w) (reset w t) := by
  exact SweepTracts.reset_reversible w hw t ht

theorem joint_splice {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (d : ℝ)
    (hw : ∀ i, ∑ a, w i a = 1)
    (T : Finset I) (f : (I → A) → (I → A) → ℝ) :
    jointMean w d f = jointMean w d (fun x y =>
      jointMean w d (fun u v => f (splice T x u) (splice T y v))) := by
  exact SweepTracts.joint_splice w d hw T f

theorem reset_expansion {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (f : (I → A) → ℝ) (t : ℝ) (x : I → A) :
    future w f t x =
      ∑ J : Finset I, Real.exp (-(J.card:ℝ) * t) * level w f J x := by
  exact SweepTracts.reset_expansion w f t x

theorem level_eigenvalue {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : (I → A) → ℝ) (J : Finset I) (x : I → A) :
    lap (jump w) (level w f J) x = (J.card:ℝ) * level w f J x := by
  exact SweepTracts.level_eigenvalue w hw f J x

theorem profile_polynomial {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (C : (I → A) → Bool)
    (ν : (I → A) → ℝ) (hν : ∑ x, ν x = 1) (d : ℝ) :
    (linkage w C ν).eval (Real.exp (-d)) = mean ν (future w (score C) d) ∧
    (linkage w C ν).eval 0 = mean (productLaw w) (score C) ∧
    (linkage w C ν).eval 1 = mean ν (score C) := by
  exact SweepTracts.profile_polynomial w C ν hν d

theorem first_threshold {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (C : (I → A) → Bool)
    (ν : (I → A) → ℝ) (hν : ∑ x, ν x = 1)
    (b : ℝ) (h₀ : mean (productLaw w) (score C) < b) (h₁ : b < mean ν (score C)) :
    ∃ d, IsLeast {d : ℝ | 0 < d ∧ mean ν (future w (score C) d) = b} d := by
  exact SweepTracts.first_threshold w C ν hν b h₀ h₁

theorem conditional_profile {S : Type*} [Fintype S]
    (π : S → ℝ) (K : S → S → ℝ) (C : S → Bool) (p : ℝ)
    (hπ : ∑ x, π x = 1) (hp : mean π (score C) = p) (hp₀ : 0 < p)
    (hr : reversible π K) (hk : ∀ x, ∑ y, K x y = 1) :
    p * (mean (conditioned π C p) (fun x => ∑ y, K x y * score C y) - p) =
      ∑ x, π x * centered C p x * ∑ y, K x y * centered C p y := by
  exact SweepTracts.conditional_profile π K C p hπ hp hp₀ hr hk

theorem covariance_series {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p t : ℝ) :
    neutralCov (productLaw w) C p (future w (centered C p)) t =
      ∑ J : Finset I, Real.exp (-(J.card:ℝ) * t) *
        ∑ x, productLaw w x * (level w (centered C p) J x)^2 := by
  exact SweepTracts.covariance_series w hw C p t

theorem neutral_threshold {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p b : ℝ) (hp : mean (productLaw w) (score C) = p)
    (h₀ : 0 < p) (hb : p < b) (hb' : b < 1) :
    ∃! d : ℝ, 0 < d ∧ mean (conditioned (productLaw w) C p) (future w (score C) d) = b := by
  exact SweepTracts.neutral_threshold w hw hw₁ C p b hp h₀ hb hb'

theorem first_refresh {S : Type*} [Fintype S]
    (q : S → S → ℝ) (C : S → Bool) (z : ℝ) (r f : S → ℝ) :
    killed q C z r f ↔ ∀ x, if C x then
      ((∑ y, q x y) + z) * f x = r x + ∑ y, q x y * f y else f x = r x := by
  exact SweepTracts.first_refresh q C z r f

theorem killed_unique {S : Type*} [Fintype S]
    (q : S → S → ℝ) (C : S → Bool) (z : ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hz : 0 ≤ z) (he : escape q C) (r : S → ℝ) :
    ∃! f, killed q C z r f := by
  exact SweepTracts.killed_unique q C z hq hz he r

theorem escape_from_mean {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hn : ∀ i a, 0 ≤ w i a)
    (hw : ∀ i, ∑ a, w i a = 1) (C : (I → A) → Bool)
    (h : mean (productLaw w) (score C) < 1) : escape (jump w) C := by
  exact SweepTracts.escape_from_mean w hn hw C h

theorem refresh_integral {S : Type*} [Fintype S]
    (q : S → S → ℝ) (C : S → Bool) (z : ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hz : 0 ≤ z) (he : escape q C) (r f : S → ℝ) :
    killed q C z r f ↔ ∀ x, f x =
      if C x then
        ∫ t in Set.Ioi (0:ℝ), Real.exp (-((∑ y, q x y) + z) * t) *
          (r x + ∑ y, q x y * f y)
      else r x := by
  exact SweepTracts.refresh_integral q C z hq hz he r f

theorem two_sides {S : Type*} [Fintype S]
    (ν : S → ℝ) (μ : S → Measure ℝ)
    (hp : ∀ x, IsProbabilityMeasure (μ x))
    (hi : ∀ x, Integrable (fun y => y) (μ x)) (u F : S → ℝ) (z : ℝ)
    (hu : ∀ x, (∫ y, y ∂μ x) = u x)
    (hf : ∀ x, (∫ y, Real.exp (-z*y) ∂μ x) = F x) :
    (∑ x, ν x * ∫ a, ∫ b, a + b ∂μ x ∂μ x) = 2 * mean ν u ∧
    (∑ x, ν x * ∫ a, ∫ b, Real.exp (-z*(a+b)) ∂μ x ∂μ x) =
      mean ν (fun x => (F x)^2) := by
  exact SweepTracts.two_sides ν μ hp hi u F z hu hf

theorem energy_formula {S : Type*} [Fintype S]
    (π : S → ℝ) (q : S → S → ℝ) (f g : S → ℝ)
    (hr : reversible π q) :
    2 * energy π q f g =
      ∑ x, ∑ y, π x * q x y * (f x - f y) * (g x - g y) := by
  exact SweepTracts.energy_formula π q f g hr

theorem neutral_energy_bound {S : Type*} [Fintype S]
    (π : S → ℝ) (q : S → S → ℝ) (C : S → Bool)
    (u g : S → ℝ) (p : ℝ) (hr : reversible π q)
    (hu : killed q C 0 (fun x => if C x then 1 else 0) u)
    (hg : ∀ x, lap q g x = centered C p x) :
    (1-p)^2 * mean π u ≤ ∑ x, π x * centered C p x * g x := by
  exact SweepTracts.neutral_energy_bound π q C u g p hr hu hg

theorem poisson {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (f : (I → A) → ℝ) (hf : mean (productLaw w) f = 0) (x : I → A) :
    lap (jump w) (potential w f) x = f x := by
  exact SweepTracts.poisson w hw f hf x

theorem integrated_covariance {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (u : (I → A) → ℝ)
    (hp : mean (productLaw w) (centered C p) = 0)
    (hu : killed (jump w) C 0 (fun x => if C x then 1 else 0) u) :
    (1-p)^2 * mean (productLaw w) u ≤
      ∫ t in Set.Ioi (0 : ℝ), neutralCov (productLaw w) C p (future w (centered C p)) t := by
  exact SweepTracts.integrated_covariance w hw hw₁ C p u hp hu

theorem pair_mean {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j : I) (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A) :
    mean (productLaw w) (together i j) = uniformCell A := by
  exact SweepTracts.pair_mean w hw i j hij hi

theorem triple_mean {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A) :
    mean (productLaw w) (fun x => together i j x * together j k x) =
      (uniformCell A)^2 := by
  exact SweepTracts.triple_mean w hw i j k hij hik hjk hi hj

theorem linked_pairs {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) (hl : ∀ a, w l a = uniformCell A) :
    jointMean w d (fun x y => pairContrast i j x * pairContrast k l y) =
      Real.exp (-d)^2 * (if (i = k ∧ j = l) ∨ (i = l ∧ j = k)
        then uniformCell A * (1-uniformCell A) else 0) := by
  exact SweepTracts.linked_pairs w hw d i j k l hij hkl hi hj hk hl

theorem edge_overlap {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hw₀ : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (i j k l : I) (hij : i ≠ j)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) (hl : ∀ a, w l a = uniformCell A) :
    jointMean w d (agreement i j k l) ≤
      (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then Real.exp (-d)^2 else 0) +
       2 * uniformCell A := by
  exact SweepTracts.edge_overlap w hw hw₀ d hd i j k l hij hi hj hk hl

theorem increment_bound {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (E F : Finset (I × I)) (u v : I × I → ℝ)
    (hE : legal w E) (hF : legal w F)
    (hu : ∀ e ∈ E, |u e| ≤ 1) (hv : ∀ f ∈ F, |v f| ≤ 1) :
    jointMean w d (fun x y => signal E u x * signal F v y) ≤
      Real.exp (-d)^2 * uniformCell A * overlap E F := by
  exact SweepTracts.increment_bound w hw d E F u v hE hF hu hv

theorem overlap_bound {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hw₀ : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (E F : Finset (I × I)) (hE : legal w E) (hF : legal w F) :
    jointMean w d (continued E F) ≤
      Real.exp (-d)^2 * overlap E F + E.card * F.card * (2 * uniformCell A) := by
  exact SweepTracts.overlap_bound w hw hw₀ d hd E F hE hF

theorem triplet_split {I A : Type*} [Fintype A] [DecidableEq A]
    (x : I → A) (i j k : I) (tie : Bool) :
    tripletChange (x i) (x j) (x k) tie =
      (pairContrast i k x + pairContrast j k x - 2 * pairContrast i j x) / 3 +
      together i j x * together j k x * ((if tie then 1 else 0) - 2/3) := by
  exact SweepTracts.triplet_split x i j k tie

theorem change_product {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (ℓ : I) (hℓ : fairVote w σ ℓ) (S : Finset I) (hs : ℓ ∉ S)
    (d : ℝ) (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (i j k i' j' k' : I) (h : distinct i j k) (h' : distinct i' j' k')
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hi' : i' ∈ S) (hj' : j' ∈ S) (hk' : k' ∈ S) :
    both w d (change σ i j k ℓ) (change σ i' j' k' ℓ) =
      both w d (signal (triangle i j k) (weights i j))
        (signal (triangle i' j' k') (weights i' j')) +
      Real.exp (-d) * (2/9) * both w d (collision i j k) (collision i' j' k') := by
  exact SweepTracts.change_product w hw σ ℓ hℓ S hs d hn hd i j k i' j' k' h h' hi hj hk hi' hj' hk'

theorem change_bound {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (ℓ : I) (hℓ : fairVote w σ ℓ) (S : Finset I) (hs : ℓ ∉ S)
    (d : ℝ) (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (i j k i' j' k' : I) (h : distinct i j k) (h' : distinct i' j' k')
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hi' : i' ∈ S) (hj' : j' ∈ S) (hk' : k' ∈ S)
    (huni : ∀ l ∈ S, ∀ a, w l a = uniformCell A) :
    both w d (change σ i j k ℓ) (change σ i' j' k' ℓ) ≤
      Real.exp (-d)^2 * uniformCell A * overlap (triangle i j k) (triangle i' j' k') +
      Real.exp (-d) * (uniformCell A)^2 := by
  exact SweepTracts.change_bound w hw σ ℓ hℓ S hs d hn hd i j k i' j' k' h h' hi hj hk hi' hj' hk' huni

theorem root_mean {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I)
    (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c : A ⊕ A) (hd : distinct a b c) :
    mean (productLaw w) (rootSignal σ last ρ a b c) = 0 := by
  exact SweepTracts.root_mean w hw σ last ρ S h a b c hd

theorem branch_mean {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I)
    (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchValid w σ last ρ S s) (a b c : A) (hab : a ≠ b) :
    mean (productLaw w) (branchSignal σ last ρ s a b c) = 0 := by
  exact SweepTracts.branch_mean w hw σ last ρ s S h a b c hab

theorem neutral_match {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I) (pick : (I → A) → A × A × A) (h : branchValid w σ last ρ S s) (hp : terminal w S pick)
    :
    mean (productLaw w) (score (treeMatch σ last ρ s pick)) = neutralAgreement A s.length := by
  exact SweepTracts.neutral_match w hw σ last ρ s S pick h hp

theorem root_covariance {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)
    (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c a' b' c' : A ⊕ A)
    (habc : distinct a b c) (habc' : distinct a' b' c') :
    both w d (rootSignal σ last ρ a b c) (rootSignal σ last ρ a' b' c') ≤
      rootBound (uniformCell A) (Real.exp (-d)) ρ.length
        (overlap (rootEdges ρ a b c) (rootEdges ρ a' b' c')) := by
  exact SweepTracts.root_covariance w hw hn σ last d hd ρ S h a b c a' b' c' habc habc'

theorem branch_covariance {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)
    (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchValid w σ last ρ S s) (a b c a' b' c' : A) (hab : a ≠ b) (hab' : a' ≠ b') :
    both w d (branchSignal σ last ρ s a b c) (branchSignal σ last ρ s a' b' c') ≤
      branchBound (uniformCell A) (Real.exp (-d)) ρ.length
        (overlap (branchEdges s a b) (branchEdges s a' b')) := by
  exact SweepTracts.branch_covariance w hw hn σ last d hd ρ s S h a b c a' b' c' hab hab'

theorem neutral_tree_covariance {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I) (pick : (I → A) → A × A × A) (h : branchValid w σ last ρ S s) (hp : terminal w S pick)
    [Nontrivial A] (d : ℝ) (hd : 0 < d)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A) :
    let C := treeMatch σ last ρ s pick
    let p := neutralAgreement A s.length
    neutralCov (productLaw w) C p (future w (centered C p)) d * (1-Real.exp (-d)) ≤
      12 * uniformCell A * Real.exp (-d) := by
  exact SweepTracts.neutral_tree_covariance w hw hn σ last ρ s S pick h hp d hd hJ

theorem integrated_envelope (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    IntegrableOn (fun d => 13*q*Real.exp (-d)/(1-(1-q)*Real.exp (-d))) (Set.Ioi (0:ℝ)) ∧
    (∫ d in Set.Ioi (0:ℝ), 13*q*Real.exp (-d)/(1-(1-q)*Real.exp (-d))) =
    13*q*Real.log q⁻¹ / (1-q) := by
  exact SweepTracts.integrated_envelope q hq hq'

theorem neutral_width {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (u : (I → A) → ℝ)
    (hp : mean (productLaw w) (score C) = p) (h₀ : 0 < p) (h₁ : p < 1)
    (hu : killed (jump w) C 0 (fun x => if C x then 1 else 0) u)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hc : ∀ d > 0, neutralCov (productLaw w) C p (future w (centered C p)) d *
      (1-Real.exp (-d)) ≤ 12*q*Real.exp (-d)) :
    2 * mean (conditioned (productLaw w) C p) u ≤
    26*q*Real.log q⁻¹ / ((1-q)*p*(1-p)^2) := by
  exact SweepTracts.neutral_width w hw hw₁ C p u hp h₀ h₁ hu q hq hq' hc

theorem neutral_chromosome {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    [Nontrivial A] (w : I → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I))
    (S : Finset I) (pick : (I → A) → A × A × A)
    (h : branchValid w σ last ρ S s) (hp : terminal w S pick)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    let C := treeMatch σ last ρ s pick
    let p := neutralAgreement A s.length
    let q := uniformCell A
    let ν := conditioned (productLaw w) C p
    let eqn := fun d => 0 < d ∧ mean ν (future w (score C) d) = p + α*(1-p)
    (∃! d, eqn d) ∧
    (∀ d, eqn d → d ≤ 12*q/(α*p*(1-p))) ∧
    (∀ z ≥ 0, ∀ r, ∃! u, killed (jump w) C z r u) ∧
    (∀ u, killed (jump w) C 0 (score C) u →
      2*mean ν u ≤ 26*q*Real.log q⁻¹ / ((1-q)*p*(1-p)^2)) := by
  exact SweepTracts.neutral_chromosome w hw hn σ last ρ s S pick h hp hJ α ha ha'

theorem founder {I A : Type*}
    (x : I → A) (s : List (A → I)) (S : Set A) (f : A)
    (hc : carriers x s S f) : ∀ a ∈ S, ancestor x s a = f := by
  exact SweepTracts.founder x s S f hc

theorem core_certificate {I A : Type*} [DecidableEq I]
    (x : I → A) (s : List (A → I)) (f : A)
    (hc : carriers x s Set.univ f) (E : Finset (A × A)) :
    (coreRows x s E).card ≤ 2 * s.length * E.card ∧
    ∀ y : I → A, (∀ i ∈ coreRows x s E, y i = x i) →
      ∀ z ∈ E, ancestor y s z.1 = f ∧ ancestor y s z.2 = f := by
  exact SweepTracts.core_certificate x s f hc E

theorem tree_marker {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (s : List (A → I)) (S : Finset I)
    (pick : (I → A) → A × A × A) (hp : terminal w S pick) (h : branchFree w σ last ρ S s) :
    mean (productLaw w) (score (treeMatch σ last ρ s pick)) =
      1 - (2/3) * mean (productLaw w)
        (fun x => stayApart (matrices w s) (pick x).1 (pick x).2.1) := by
  exact SweepTracts.tree_marker w hw σ last ρ s S pick hp h

theorem neutral_survival {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (n : ℕ) (a b : A) :
    stayApart (List.replicate n (neutralRow A)) a b =
      if a = b then 0 else nonmerge A ^ n := by
  exact SweepTracts.neutral_survival n a b

theorem preserved_pair {I A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (t : ℝ) (x : I → A) (s : List (A → I))
    (a b : A) (ht : 0 ≤ t) (ht' : t ≤ 1) (h : ancestor x s a = ancestor x s b) :
    stayApart (s.map (markerRow t x)) a b ≤ 1 - t^(2*s.length) := by
  exact SweepTracts.preserved_pair t x s a b ht ht' h

theorem hard_sweep_profile {I A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (t : ℝ) (x : I → A) (s : List (A → I))
    (a b f : A) (ht : 0 ≤ t) (ht' : t ≤ 1) (h : carriers x s Set.univ f)
    (v : ℝ) (J : ℕ) (hv : 0 < v) :
    1 - (1 - t^(2*s.length)) / v^s.length ≤
      normalizedGain (speciesMatch v J (v^s.length))
        (speciesMatch v J (stayApart (s.map (markerRow t x)) a b)) := by
  exact SweepTracts.hard_sweep_profile t x s a b f ht ht' h v J hv

theorem sweep_profile {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (s : List (A → I)) (μ : (I → A) → ℝ)
    (d : ℝ) (f : (I → A) → ℝ) :
    mean (sweepLaw w s μ) (future w f d) = mean μ (fun x =>
      mean (productLaw (crossing w s x (Real.exp (-d)))) f) := by
  exact SweepTracts.sweep_profile w hw s μ d f

theorem sweep_gain {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick)
    (μ : (I → A) → ℝ) (hμ : founding s μ)
    (d : ℝ) (hd : 0 ≤ d) :
    let C := treeMatch σ last ρ (r ++ s ++ z) pick
    let p := neutralAgreement A (r ++ s ++ z).length
    1 - (1 - Real.exp (-d)^(2*s.length)) / (1-uniformCell A)^s.length ≤
      normalizedGain p (mean (sweepLaw w s μ) (future w (score C) d)) := by
  exact SweepTracts.sweep_gain w hw hn σ last ρ S r s z h pick hp μ hμ d hd

theorem sweep_centre {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick) (μ : (I → A) → ℝ) (hμ : founding s μ)
    :
    mean (sweepLaw w s μ) (score (treeMatch σ last ρ (r++s++z) pick)) = 1 := by
  exact SweepTracts.sweep_centre w hw hn σ last ρ S r s z h pick hp μ hμ

theorem sweep_first {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick) (μ : (I → A) → ℝ) (hμ : founding s μ)
    (hB : 0 < s.length) (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    let C := treeMatch σ last ρ (r++s++z) pick
    let p := neutralAgreement A (r++s++z).length
    ∃ d : ℝ, IsLeast {d : ℝ | 0 < d ∧
      mean (sweepLaw w s μ) (future w (score C) d) = p + α*(1-p)} d ∧
      (1-α)*(1-uniformCell A)^s.length/(2*s.length) ≤ d := by
  exact SweepTracts.sweep_first w hw hn σ last ρ S r s z h pick hp μ hμ hB α ha ha'

theorem switch_probability {I A : Type*} [DecidableEq I] [DecidableEq A]
    [Fintype I] [Fintype A] (w : I → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw : ∀ i, ∑ a, w i a = 1) (d : ℝ) (hd : 0 ≤ d)
    (s r : List (A → I)) (a b : A) (x : I → A) :
    future w (fun y => switches (entry s r a b x) (entry s r a b y)) d x ≤
      (s.length + (r.length : ℝ)) * d := by
  exact SweepTracts.switch_probability w hw₀ hw d hd s r a b x

theorem visits_bound {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (r t : List (A → I)) (a b : A) (δ : ℝ)
    (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (hδ : 0 ≤ δ)
    (n : ℕ) (x : I → A) :
    mean (visits w r t a b δ n x) (fun E => (E.card:ℝ)) ≤
      1 + (r.length + (t.length:ℝ)) * (n * δ) := by
  exact SweepTracts.visits_bound w r t a b δ hw hw' hδ n x

theorem simultaneous_capture {I A : Type*} [DecidableEq I]
    {W : Type*} [Fintype W]
    (w : W → ℝ) (E : W → Finset (A × A)) (x : I → A) (s : List (A → I))
    (f : A) (d m : ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hc : carriers x s Set.univ f) (hd : 0 ≤ d)
    (he : ∑ i, w i * (E i).card ≤ m) :
    Real.exp (-2 * s.length * d * m) ≤ intact w E x s d := by
  exact SweepTracts.simultaneous_capture w E x s f d m hw hw₁ hc hd he

theorem grid_survival {I A : Type*} [DecidableEq I] [DecidableEq A] [Fintype I] [Fintype A] (w : I → A → ℝ) (r t s : List (A → I)) (a b : A) (δ : ℝ)
    (C : (I → A) → Bool)
    (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (hδ : 0 ≤ δ)
    (hs : separate r t s) (hc : conclusive C r t s a b)
    (n : ℕ) (x : I → A) (f : A) (hf : carriers x s Set.univ f) :
    Real.exp (-2 * s.length * (n*δ) *
      (1 + (r.length + (t.length:ℝ)) * (n*δ))) ≤ grid w C δ n x := by
  exact SweepTracts.grid_survival w r t s a b δ C hw hw' hδ hs hc n x f hf

theorem visited_mean {A W : Type*} [DecidableEq A] [Fintype W]
    (w : W → ℝ) (f : W → ℕ → A × A) (δ : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (c : ℝ)
    (hs : ∀ i < n, (∑ j, w j * switches (f j i) (f j (i+1))) ≤ c * δ i) :
    (∑ j, w j * (visited (f j) n).card) ≤ 1 + c * ∑ i ∈ Finset.range n, δ i := by
  exact SweepTracts.visited_mean w f δ n hw hw₁ c hs

theorem reset_derivative {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw' : ∀ i, ∑ c, w i c = 1) (u : (I → A) → ℝ)
    (x : I → A) :
    HasDerivAt (fun d => future w u d x) (-lap (jump w) u x) 0 := by
  exact SweepTracts.reset_derivative w hw' u x

theorem grid_upper {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (fun x => score C x) u)
    (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (he : ∀ x, C x = true → c * δ + future w u δ x ≤ u x)
    (n : ℕ) (x : I → A) :
    c * (n*δ) * grid w C δ n x ≤ u x := by
  exact SweepTracts.grid_upper w hw hw' C u hu δ c hδ hc he n x

theorem sweep_reach {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (fun x => score C x) u)
    (r t s : List (A → I)) (a b : A)
    (hs : separate r t s) (hc : conclusive C r t s a b)
    (x : I → A) (f : A) (hf : carriers x s Set.univ f) (d : ℝ) (hd : 0 < d) :
    d * Real.exp (-2 * s.length * d *
      (1 + (r.length + (t.length:ℝ))*d)) ≤ u x := by
  exact SweepTracts.sweep_reach w hw hw' C u hu r t s a b hs hc x f hf d hd

theorem sweep_chromosome {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (S : Finset I) (r s z l l' : List (A → I)) (a b : A) (c : (I → A) → A)
    (h : branchValid w σ last ρ S (r ++ s ++ z))
    (hl : spaces l ∪ spaces l' ⊆ S) (hh : l'.length = l.length)
    (μ : (I → A) → ℝ) (hμ : founding s μ) (hB : 0 < s.length)
    (u : (I → A) → ℝ)
    (hu : killed (jump w) (treeMatch σ last ρ (r++s++z) (paths l l' a b c))
      0 (score (treeMatch σ last ρ (r++s++z) (paths l l' a b c))) u) :
    Real.exp (-1) / (s.length + Real.sqrt ((l.length + r.length:ℝ) * s.length)) ≤
      2 * mean (sweepLaw w s μ) u := by
  exact SweepTracts.sweep_chromosome w hw hn σ last ρ S r s z l l' a b c h hl hh μ hμ hB u hu

theorem depth_bound (N C : ℝ) (L : ℕ) (hN : 2 ≤ N) (hL : L ≤ C*N) :
    Real.exp (-2*C) ≤ (1-1/N)^L := by
  exact SweepTracts.depth_bound N C L hN hL

theorem root_depth (N : ℝ) (J : ℕ) (hN : 2 ≤ N) (hJ : N*Real.log N ≤ J) :
    (1-1/N)^J ≤ 1/N := by
  exact SweepTracts.root_depth N J hN hJ

theorem finite_comparison (N C H α : ℝ) (L B : ℕ) (d e u v : ℝ)
    (hn : 2 ≤ N) (hb : 0 < B) (hB : B ≤ L) (hL : L ≤ C*N) (hH : H ≤ C*N)
    (ha : 0 < α) (ha' : α < 1)
    (hd : let p := 1 - (2/3)*(1-1/N)^L
          d ≤ 12*(1/N)/(α*p*(1-p)))
    (he : (1-α)*(1-1/N)^B/(2*B) ≤ e)
    (hu : let p := 1 - (2/3)*(1-1/N)^L
          u ≤ 26*(1/N)*Real.log (1/N)⁻¹/((1-1/N)*p*(1-p)^2))
    (hv : Real.exp (-1)/(B+Real.sqrt (H*B)) ≤ v) :
    d/e ≤ 108/(α*(1-α)*Real.exp (-2*C)^2) * (B/N) ∧
    u/v ≤ 702/(Real.exp (-1)*Real.exp (-2*C)^2) *
      Real.sqrt (C*(B*Real.log N^2/N)) := by
  exact SweepTracts.finite_comparison N C H α L B d e u v hn hb hB hL hH ha ha' hd he hu hv

theorem hard_sweep_comparison {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    [Nontrivial A] (w : I → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (S : Finset I) (r s z l l' : List (A → I)) (a b : A) (c : (I → A) → A)
    (h : branchValid w σ last ρ S (r++s++z))
    (hp : terminal w S (paths l l' a b c)) (hl : spaces l ∪ spaces l' ⊆ S)
    (hh : l'.length = l.length) (μ : (I → A) → ℝ) (hμ : founding s μ) (hB : 0 < s.length)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) (M : ℝ)
    (hL : ((r++s++z).length:ℝ) ≤ M * Fintype.card A)
    (hH : (l.length:ℝ) + r.length ≤ M * Fintype.card A) :
    let N := (Fintype.card A:ℝ)
    let C := treeMatch σ last ρ (r++s++z) (paths l l' a b c)
    let p := neutralAgreement A (r++s++z).length
    let ν := conditioned (productLaw w) C p
    let η := sweepLaw w s μ
    let roots := fun law => {d : ℝ | 0 < d ∧ mean law (future w (score C) d) = p + α*(1-p)}
    ∃ d e u, IsLeast (roots ν) d ∧ IsLeast (roots η) e ∧ killed (jump w) C 0 (score C) u ∧
      0 < 2 * mean ν u ∧ 0 < 2 * mean η u ∧
      d/e ≤ 108/(α*(1-α)*Real.exp (-2*M)^2) * (s.length/N) ∧
      2 * mean ν u / (2 * mean η u) ≤ 702/(Real.exp (-1)*Real.exp (-2*M)^2) *
        Real.sqrt (M*(s.length*Real.log N^2/N)) := by
  exact SweepTracts.hard_sweep_comparison w hw hn σ last ρ S r s z l l' a b c h hp hl hh μ hμ hB hJ α ha ha' M hL hH

theorem small_window (B : ℕ → ℝ) (b : ℝ)
    (hB : ∀ᶠ n : ℕ in atTop, 0 ≤ B n ∧ B n ≤ b*Real.log n) :
    Tendsto (fun n : ℕ => B n * Real.log n^2 / n) atTop (𝓝 0) := by
  exact SweepTracts.small_window B b hB

theorem vanishing_ratios (C α : ℝ) (B d e u v : ℕ → ℝ)
    (hB : Tendsto (fun n : ℕ => B n * Real.log n^2 / n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ B n ∧ 0 ≤ d n/e n ∧ 0 ≤ u n/v n ∧
      d n/e n ≤ 108/(α*(1-α)*Real.exp (-2*C)^2) * (B n/n) ∧
      u n/v n ≤ 702/(Real.exp (-1)*Real.exp (-2*C)^2) *
        Real.sqrt (C*(B n*Real.log n^2/n))) :
    Tendsto (fun n => d n/e n) atTop (𝓝 0) ∧ Tendsto (fun n => u n/v n) atTop (𝓝 0) := by
  exact SweepTracts.vanishing_ratios C α B d e u v hB h

theorem covariance_decay {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (w : I → A → ℝ)
    (hn : ∀ i a, 0 ≤ w i a) (hw : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (hp : mean (productLaw w) (score C) = p)
    (a b : ℝ) (hab : a ≤ b) :
    let c := neutralCov (productLaw w) C p (future w (centered C p))
    c b ≤ Real.exp (a-b) * c a := by
  exact SweepTracts.covariance_decay w hn hw C p hp a b hab

theorem root_threshold (c : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (q p α : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < α) (ha' : α < 1)
    (hc : ∀ J, Continuous (f J)) (h₀ : ∀ J, f J 0 = p*(1-p))
    (h : ∀ J d, |c d - f J d| ≤ 2*(1-q)^J)
    (hs : ∀ J a b, 0 ≤ a → a ≤ b → f J b ≤ Real.exp (a-b) * f J a)
    (hu : ∀ᶠ J in atTop, ∀ d > 0, f J d * (1-Real.exp (-d)) ≤ 12*q*Real.exp (-d)) :
    Continuous c ∧ (∃! d, 0 < d ∧ c d = α*p*(1-p)) ∧
      ∀ d > 0, c d = α*p*(1-p) → d ≤ 12*q/(α*p*(1-p)) := by
  exact SweepTracts.root_threshold c f q p α hq hq' hp hp' ha ha' hc h₀ h hs hu

theorem root_reach (S : ℝ → ℝ) (T : ℕ → ℝ → ℝ) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1)
    (hT : ∀ J, Measurable (T J)) (hS : Measurable S)
    (ht : ∀ d > 0, ∀ J, 0 ≤ T J d ∧ T J d ≤ (1-ζ)^⌊d⌋₊)
    (hc : ∀ d > 0, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ J, |T J d - S d| ≤ r^J) :
    IntegrableOn S (Set.Ioi 0) ∧
      Tendsto (fun J => ∫ d in Set.Ioi 0, T J d) atTop (𝓝 (∫ d in Set.Ioi 0, S d)) := by
  exact SweepTracts.root_reach S T ζ hζ hζ' hT hS ht hc

theorem offspring_mean (n : ℕ) (p : ℝ)
    : ∑ i ∈ Finset.range (n+1), offspring n p i * i = n*p := by
  exact SweepTracts.offspring_mean n p

theorem offspring_inverse (n : ℕ) (p : ℝ)
    (hp : p ≤ 1) :
    ∑ i ∈ Finset.range (n+1), offspring n p i * (((n:ℝ)+1)*p / (i+1)) ≤ 1 := by
  exact SweepTracts.offspring_inverse n p hp

theorem fitness_moment (n : ℕ) (w : ℝ) (k : ℕ) (hn : 0 < n) (hw : 1 < w)
    (hk : k ≤ n) :
    ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * (1/w)^i ≤ (1/w)^k := by
  exact SweepTracts.fitness_moment n w k hn hw hk

theorem zero_bound (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)
    (t : ℕ) : generation n w t 0 ≤ 1/w := by
  exact SweepTracts.zero_bound n w hn hw t

theorem odds_growth (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    Real.log ((n+1:ℝ)*p) - Real.log (n*(1-p)+1:ℝ) ≤
    ∑ i ∈ Finset.range (n+1), offspring n p i * odds n i := by
  exact SweepTracts.odds_growth n p hp hp'

theorem drift_comparison (n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w)
    (hk : 0 < k) (hk' : k < n) :
    odds n k + driftGap w k ≤
      Real.log ((n+1:ℝ)*share n w k) - Real.log (n*(1-share n w k)+1:ℝ) := by
  exact SweepTracts.drift_comparison n w k hw hk hk'

theorem extinction (n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w)
    (K : ℝ) (hk : k < n) (hs : (k:ℝ) ≤ K) (hn' : 2*K ≤ n) :
    Real.exp (-2*w*K) ≤ offspringLaw n w k 0 := by
  exact SweepTracts.extinction n w k hw K hk hs hn'

theorem merit_increase (n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K)
    (hk : 0 < k) (hk' : k < n) (hn' : 2*K ≤ n) :
    merit n w K k + driftGap w K ≤
      ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * merit n w K i := by
  exact SweepTracts.merit_increase n w k hw K hk₀ hk₁ hk hk' hn'

theorem absorption_bound (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)
    (t : ℕ) :
    (t:ℝ)*driftGap w K * interior n w t ≤ 2*Real.log (n+1:ℝ) + bonus w K := by
  exact SweepTracts.absorption_bound n w hn hw K hk₀ hk₁ hn' t

theorem fixation (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)
    (t : ℕ) (ht : window n w K ≤ t) :
    (1-1/w)/2 ≤ generation n w t n := by
  exact SweepTracts.fixation n w hn hw K hk₀ hk₁ hn' t ht

theorem logarithmic_window (n : ℕ) (w : ℝ) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K)
    (hn₂ : 2 ≤ n) :
    (window n w K : ℝ) ≤
      ((8 + 2*bonus w K/Real.log 2)/(driftGap w K*(1-1/w)) + 1/Real.log 2) *
      Real.log n := by
  exact SweepTracts.logarithmic_window n w hw K hk₀ hk₁ hn₂

theorem choose_cutoff (w : ℝ) (hw : 1 < w) :
    ∃ K : ℝ, 0 < K ∧ w+1 < (w-1)*K := by
  exact SweepTracts.choose_cutoff w hw

theorem block_loss (B m : ℕ) (t r u a : ℝ) (f x z : ℕ → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) (hF : classFlow B t r a f x z) (hR : regularFrequency B m r u f)
    (b l : ℕ) (hl : l ≤ m) (hB : b*m+l ≤ B) :
    z (b*m+l) ≤ z (b*m) + blockCost m t u a := by
  exact SweepTracts.block_loss B m t r u a f x z ht ht' hu ha hF hR b l hl hB

theorem total_loss (B m : ℕ) (t r u a : ℝ) (f x z : ℕ → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) (hF : classFlow B t r a f x z) (hR : regularFrequency B m r u f)
    (k : ℕ) (hk : B ≤ k*m) : z B ≤ k * blockCost m t u a := by
  exact SweepTracts.total_loss B m t r u a f x z ht ht' hu ha hF hR k hk

theorem selected_flow {A : Type*} [Fintype A] [DecidableEq A]
    (B : ℕ) (t : ℝ) (g : ℕ → A → Bool)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : compatible B g)
    (x y : A) (c : Bool) (R : ℝ) (hR : 0 < R) :
    classFlow B t (R/Fintype.card A) (1/R)
      (fun i => frequency (g i) c) (tagged (trial t g) g x y c)
      (mergers (trial t g) g x y c) := by
  exact SweepTracts.selected_flow B t g ht ht' hg x y c R hR

theorem sweep_upper {A : Type*} [Fintype A] [DecidableEq A]
    (B m k : ℕ) (hk : B ≤ k*m) (t u R : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hR : 0 < R)
    (g : ℕ → A → Bool) (hg : compatible B g)
    (hreg : ∀ c, regularFrequency B m (R/Fintype.card A) u (fun i => frequency (g i) c))
    (x y : A) (hxy : x ≠ y) :
    1 - selectedFailure t g B x y ≤ 2*k*blockCost m t u (1/R) := by
  exact SweepTracts.sweep_upper B m k hk t u R ht ht' hu hR g hg hreg x y hxy

theorem class_growth (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)
    (c : Bool) (k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n+1), offspringLaw n w k i * proportion n c i)
      ≤ w * proportion n c k := by
  exact SweepTracts.class_growth n w hn hw c k hk

theorem path_fixation {Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (h : countLaw n B w μ K)
    : ∑ o, fixedWeight n μ K o = generation n w B n := by
  exact SweepTracts.path_fixation n B w μ K hn h

theorem descendant_bound {Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (hw : 1 < w) (h : countLaw n B w μ K)
    (c : Bool) (r : ℝ) (hr : 0 ≤ r)
    (i j : ℕ) (hi : i ≤ B) (hj : j ≤ i) :
    ∑ o, μ o * (if proportion n c (K o i) ≤ r then 1 else 0) * proportion n c (K o j)
      ≤ w^(i-j) * r := by
  exact SweepTracts.descendant_bound n B w μ K hn hw h c r hr i j hi hj

theorem irregular_probability {Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (hw : 1 < w) (h : countLaw n B w μ K)
    (m : ℕ) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 < u) :
    ∑ o, μ o * violations n B m r u (K o) ≤ outlierBound B m w r u := by
  exact SweepTracts.irregular_probability n B w μ K hn hw h m r u hr hu

theorem gain_upper {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (B m k : ℕ) (hk : B ≤ k*m) (t u R : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 < u) (hR : 0 < R)
    (w v q : ℝ) (hw : 1 < w) (hv : 0 < v) (hv' : v ≤ 1)
    (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool) (x y : Ω → A)
    (hn : 0 < Fintype.card A) (h : countLaw (Fintype.card A) B w μ K)
    (hq : 0 < q) (hp : q ≤ generation (Fintype.card A) w B (Fintype.card A))
    (hg : ∀ o, K o 0 = Fintype.card A → compatible B (g o) ∧ x o ≠ y o ∧
      ∀ c, ∀ i ≤ B, frequency (g o i) c = proportion (Fintype.card A) c (K o i)) :
    residualGain B μ K g x y t v * v^B ≤ 2*k*t^m + remainder (Fintype.card A) B m k w R u q := by
  exact SweepTracts.gain_upper B m k hk t u R ht ht' hu hR w v q hw hv hv' μ K g x y hn h hq hp hg

theorem block_parameters (w b q δ : ℝ) (k : ℕ) (hw : 1 < w)
    (hq : 0 < q) (hδ : 0 < δ) (hk : 16*Real.log w*b ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, (B:ℝ) ≤ b * Real.log n →
      ∃ m : ℕ, B ≤ k*m ∧ Real.log n ≤ 16*Real.log w*m ∧
        let R := (n:ℝ)^(1/4:ℝ)
        remainder n B m k w R (1/R) q < δ := by
  exact SweepTracts.block_parameters w b q δ k hw hq hδ hk

theorem distance_bound (M d α w : ℝ) (n m k B : ℕ) (hN : 2 ≤ (n:ℝ))
    (hB : (B:ℝ) ≤ M * n) (hm : Real.log n ≤ 16*Real.log w*m)
    (ha : 0 < α) (hd : 0 ≤ d) (hw : 1 < w)
    (h : α*(1-1/(n:ℝ))^B ≤ 2*k*Real.exp (-d)^m + α*Real.exp (-2*M)/2) :
    d * Real.log n ≤ 16*Real.log w * Real.log (4*k/(α*Real.exp (-2*M))) := by
  exact SweepTracts.distance_bound M d α w n m k B hN hB hm ha hd hw h

theorem logarithmic_upper (w M b α C : ℝ) (k : ℕ)
    (hw : 1 < w) (ha : 0 < α) (hk : 16*Real.log w*b ≤ k)
    (hC : 0 < C) (hC' : w+1 < (w-1)*C) :
    ∃ n₀ : ℕ, ∀ {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
      (B : ℕ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool) (x y : Ω → A) (d : ℝ),
      let n := Fintype.card A
      n₀ ≤ n → window n w C ≤ B → (B:ℝ) ≤ b * Real.log n → (B:ℝ) ≤ M*n →
      countLaw n B w μ K →
      (∀ o, K o 0 = n → compatible B (g o) ∧ x o ≠ y o ∧
        ∀ c, ∀ i ≤ B, frequency (g o i) c = proportion n c (K o i)) →
      0 ≤ d → α ≤ residualGain B μ K g x y (Real.exp (-d)) (1-1/n) →
      d * Real.log n ≤ 16*Real.log w * Real.log (4*k/(α*Real.exp (-2*M))) := by
  exact SweepTracts.logarithmic_upper w M b α C k hw ha hk hC hC'

theorem conditional_failure {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (B J : ℕ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool)
    (x y : Ω → A) (t v : ℝ) (hv : 0 < v)
    (h : 0 < ∑ o, fixedWeight (Fintype.card A) μ K o) :
    let ν := fixedWeight (Fintype.card A) μ K
    let F := fun o => selectedFailure t (g o) B (x o) (y o)
    normalizedGain (speciesMatch v J (v^B))
      ((∑ o, ν o * speciesMatch v J (F o)) / (∑ o, ν o)) =
        residualGain B μ K g x y t v := by
  exact SweepTracts.conditional_failure B J μ K g x y t v hv h

theorem small_lap (k : Fin 4) (r : Fin 3) (j : Bool) (f : SmallState → ℝ) :
    lap smallRate f (k,r,j) =
      k.val * (f (k,r,j) - f (k-1,r,j)) +
      (3-k.val:ℝ) * (f (k,r,j) - f (k+1,r,j)) +
      1/2 * (f (k,r,j) - f (k,0,j)) + (f (k,r,j) - f (k,1,j)) +
      1/2 * (f (k,r,j) - f (k,2,j)) +
      (if j then 2/3 else 1/3) * (f (k,r,j) - f (k,r,!j)) := by
  exact SweepTracts.small_lap k r j f

theorem small_evolution (s : SmallState) (d : ℝ) :
    smallProfile 1 s = score smallGood s ∧
    HasDerivAt (fun d => smallProfile (Real.exp (-d)) s)
      (-lap smallRate (smallProfile (Real.exp (-d))) s) d := by
  exact SweepTracts.small_evolution s d

theorem small_excess (t : ℝ) :
    normalizedGain (11/12) (mean slowLaw (smallProfile t)) = slowExcess t ∧
    normalizedGain (11/12) (mean smallNeutral (smallProfile t)) = smallExcess t ∧
    normalizedGain (11/12) (mean fastLaw (smallProfile t)) = fastExcess t := by
  exact SweepTracts.small_excess t

theorem threshold_reversal :
    (∃ x ∈ Set.Ioo (0:ℝ) 1, slowExcess x = 1/20) ∧
    (∃ y ∈ Set.Ioo (0:ℝ) 1, smallExcess y = 1/20) ∧
    (∃ z ∈ Set.Ioo (0:ℝ) 1, fastExcess z = 1/20) ∧
    ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      slowExcess x = 1/20 → smallExcess y = 1/20 → fastExcess z = 1/20 →
      -Real.log x < Real.log 2 ∧ Real.log 2 < -Real.log y ∧
        -Real.log y < Real.log 4 ∧ Real.log 4 < -Real.log z := by
  exact SweepTracts.threshold_reversal

theorem binary_step (f : Bool → Bool) (a b : Bool) :
    f a = f b ↔ a = b ∨ f false = f true := by
  exact SweepTracts.binary_step f a b

theorem projected_good (a b c x y z j : Bool) :
    smallGood (pairCount a b c,rootClass x y z,j) =
      (a || b || c || ((x == y) && (!(y == z) || j))) := by
  exact SweepTracts.projected_good a b c x y z j

theorem pair_flip (a b : Bool) (f : Bool → ℝ) :
    (f (a == b) - f (!a == b))/2 + (f (a == b) - f (a == !b))/2 =
      f (a == b) - f (!(a == b)) := by
  exact SweepTracts.pair_flip a b f

theorem count_flips (a b c : Bool) (f : Fin 4 → ℝ) :
    let k := pairCount a b c
    (f k - f (pairCount (!a) b c)) + (f k - f (pairCount a (!b) c)) +
      (f k - f (pairCount a b (!c))) =
    k.val * (f k - f (k-1)) + (3-k.val:ℝ) * (f k - f (k+1)) := by
  exact SweepTracts.count_flips a b c f

theorem root_flips (a b c : Bool) (f : Fin 3 → ℝ) :
    let r := rootClass a b c
    (f r - f (rootClass (!a) b c))/2 + (f r - f (rootClass a (!b) c))/2 +
      (f r - f (rootClass a b (!c)))/2 =
    (f r - f 0)/2 + (f r - f 1) + (f r - f 2)/2 := by
  exact SweepTracts.root_flips a b c f

theorem small_solution : killed smallRate smallGood 0 (score smallGood) smallReach := by
  exact SweepTracts.small_solution

theorem width_reversal (u : SmallState → ℝ) (hu : killed smallRate smallGood 0 (score smallGood) u) :
    mean slowLaw u = 119337371/36744504 ∧
    mean smallNeutral u = 122399413/33682462 ∧
    mean fastLaw u = 140771665/36744504 ∧
    mean slowLaw u < mean smallNeutral u ∧ mean smallNeutral u < mean fastLaw u := by
  exact SweepTracts.width_reversal u hu

theorem concordance_profile (p q a x : ℝ) (hp : 0 ≤ p ∧ p < 1)
    (hq : p < q ∧ q < 1) (ha : 0 < a) :
    q ≤ concordance p a x ↔ |x| ≤ Real.log ((1 - p) / (q - p)) / a := by
  exact SweepTracts.concordance_profile p q a x hp hq ha

theorem overlay_covariance (p joint x y xy : ℝ) :
    twoSiteConcordance p joint x y xy - overlay p x * overlay p y =
      covarianceAfterCapture p (joint - p ^ 2) x y xy := by
  exact SweepTracts.overlay_covariance p joint x y xy

theorem integrated_concordance_gain (p a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, (concordance p a x - p)) = 2 * (1 - p) / a := by
  exact SweepTracts.integrated_concordance_gain p a ha

theorem overlay_reach (Y : ℝ → Bool) (s : ℝ) (hs : 0 ≤ s)
    (h : (gaps (shifted s Y)).Nonempty) :
    reach Y ≤ reach (cover s Y) ∧ reach (cover s Y) = s + reach (shifted s Y) := by
  exact SweepTracts.overlay_reach Y s hs h

theorem independent_reach {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X → ℝ) (Y : W → ℝ → Bool) (m : ℝ)
    (hs : ∀ x, 0 ≤ S x) (hg : ∀ x y, (gaps (shifted (S x) (Y y))).Nonempty)
    (hi : Integrable S μ)
    (hi' : ∀ x, Integrable (fun y => reach (shifted (S x) (Y y))) ν)
    (hm : ∀ x, (∫ y, reach (shifted (S x) (Y y)) ∂ν) = m) :
    (∫ x, ∫ y, reach (cover (S x) (Y y)) ∂ν ∂μ) = (∫ x, S x ∂μ) + m := by
  exact SweepTracts.independent_reach μ ν S Y m hs hg hi hi' hm

theorem independent_transform {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W)
    (S : X → ℝ) (Y : W → ℝ → Bool) (z b : ℝ)
    (hs : ∀ x, 0 ≤ S x) (hg : ∀ x y, (gaps (shifted (S x) (Y y))).Nonempty)
    (hm : ∀ x, (∫ y, Real.exp (-z*reach (shifted (S x) (Y y))) ∂ν) = b) :
    (∫ x, ∫ y, Real.exp (-z*reach (cover (S x) (Y y))) ∂ν ∂μ) =
      (∫ x, Real.exp (-z*S x) ∂μ) * b := by
  exact SweepTracts.independent_transform μ ν S Y z b hs hg hm

theorem one_sided_mean_addition {I J : Type} [Fintype I] [Fintype J]
    (captureWeight : I → ℝ) (neutralWeight : J → ℝ) (reach : I → ℝ)
    (residual : I → J → ℝ) (μ : ℝ)
    (hc : (∑ i, captureWeight i) = 1) (hn : (∑ j, neutralWeight j) = 1)
    (hstationary : ∀ i, (∑ j, neutralWeight j * residual i j) = μ) :
    (∑ i, ∑ j, captureWeight i * neutralWeight j * (reach i + residual i j)) =
      (∑ i, captureWeight i * reach i) + μ := by
  exact SweepTracts.one_sided_mean_addition captureWeight neutralWeight reach residual μ hc hn hstationary

theorem exponential_mean (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioi (0:ℝ), a * (t * Real.exp (-(a*t)))) = 1/a := by
  exact SweepTracts.exponential_mean a ha

theorem exponential_core_transform (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        a ^ 2 * Real.exp (-(a + z) * (x + y))) = (a / (a + z)) ^ 2 := by
  exact SweepTracts.exponential_core_transform a z ha hz

theorem markov_capture_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    (∫ t in Set.Ioi (0 : ℝ),
        a * Real.exp (-(a + z) * t) * (1 - z / (β + z) * boundaryConcordance β δ t i)) =
      markovTransform a β δ z i := by
  exact SweepTracts.markov_capture_transform a β δ z i ha hβ hδ hz

theorem conditional_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    let f := fun t : ℝ => a * Real.exp (-(a+z)*t) * (1-z/(β+z)*boundaryConcordance β δ t i)
    (∫ x in Set.Ioi (0:ℝ), ∫ y in Set.Ioi (0:ℝ), f x * f y) =
      markovTransform a β δ z i ^ 2 := by
  exact SweepTracts.conditional_transform a β δ z i ha hβ hδ hz

theorem markov_mean (a β δ : ℝ) (i : Bool) (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    (∫ t in Set.Ioi (0:ℝ), a * (t * Real.exp (-(a*t)))) +
      (∫ t in Set.Ioi (0:ℝ), a * Real.exp (-a*t) * boundaryConcordance β δ t i / β) =
        oneSideMean a β δ i := by
  exact SweepTracts.markov_mean a β δ i ha hβ hδ

theorem concordant_conditional_gain (a β δ : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    2 * oneSideMean a β δ true - 2 / β = 2 * (β + δ) / (a * (a + β + δ)) := by
  exact SweepTracts.concordant_conditional_gain a β δ ha hβ hδ

end SweepTractsChallenge
