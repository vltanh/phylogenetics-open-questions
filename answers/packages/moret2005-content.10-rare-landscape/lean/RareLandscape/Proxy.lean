module

public import RareLandscape.Slope

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

def scaled (x : ℝ) (z : Times V) : Times V := fun e => x * z e

open Classical in
def VSet (X S : Type*) [Fintype X] [Fintype S] [DecidableEq X] : Finset (Pattern X S) :=
  univ.filter VariablePattern

omit [DecidableEq V] [Fintype V] [DecidableEq S] in
lemma mem_VSet (y : Pattern X S) : y ∈ VSet X S ↔ VariablePattern y := by
  classical
  simp [VSet]

omit [DecidableEq S] in
include T in
lemma pattern_split (f : Pattern X S → ℝ) :
    (∑ y, f y) = (∑ g, f (fun _ => g)) + ∑ y ∈ VSet X S, f y := by
  classical
  rw [← sum_filter_add_sum_filter_not univ VariablePattern f,add_comm]
  refine congrArg (· + ∑ y ∈ VSet X S, f y) (Eq.symm ?_)
  refine sum_bij (fun g _ _ => g) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun g _ => mem_filter.mpr ⟨mem_univ _,fun h => h g rfl⟩
  · exact fun g _ h _ e => (const_inj T g h).mp e
  · intro y hy
    have h := (mem_filter.mp hy).2
    unfold VariablePattern at h
    push Not at h
    obtain ⟨g,rfl⟩ := h
    exact ⟨g,mem_univ _,rfl⟩

lemma weighted_sum (f : Pattern X S → ℝ) :
    (∑ y ∈ SinglePatterns P, Weight P y * f y) =
      ∑ y ∈ VSet X S, Weight P y * f y := by
  refine sum_subset (fun y hy => (mem_VSet _).mpr (single_variable P y hy)) ?_
  intro y _ hy
  have h : ¬0 < Weight P y := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [le_antisymm (le_of_not_gt h) (weight_nonneg P y), zero_mul]

def LogCoeff (m : Pattern X S → ℝ) : ℝ :=
  ∑ y ∈ SinglePatterns P, Weight P y * log (m y)

def Score0 (ε : ℝ) (t : Times V) : ℝ :=
  ∑ g, TrueLaw P ε (fun _ => g) * log (FittedLaw P F T t (fun _ => g))

def Proxy (ε β : ℝ) (t : Times V) (m : Pattern X S → ℝ) : ℝ :=
  Score0 P F T ε t + ∑ y ∈ VSet X S,
    TrueLaw P ε y * log (β ^ MinCount T F.Q y * m y)

def Center (ε : ℝ) : ℝ := C0 P + ε * K P F T * log ε

def Reduced (ε : ℝ) (t : Times V) : ℝ :=
  (FitScore P F T ε t - Center P F T ε) / ε

def Residue (β : ℝ) (z : Times V) (y : Pattern X S) : ℝ :=
  FittedLaw P F T (scaled β z) y / β ^ MinCount T F.Q y

lemma score_split (ε : ℝ) (t : Times V) :
    FitScore P F T ε t = Score0 P F T ε t +
      ∑ y ∈ VSet X S, TrueLaw P ε y * log (FittedLaw P F T t y) :=
  pattern_split T _

lemma proxy_eq (ε β : ℝ) (hβ : 0 < β) (z : Times V) :
    Proxy P F T ε β (scaled β z) (Residue P F T β z) =
      FitScore P F T ε (scaled β z) := by
  rw [score_split]
  simp [Proxy, Residue, mul_div_cancel₀ _ (pow_ne_zero _ hβ.ne')]

omit [Fintype X] [DecidableEq X] in
lemma residue_limit (z : I → Times V) (w : Times V) (hb : Ray l β)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e))) (y : Pattern X S) :
    Tendsto (fun i => Residue P F T (β i) (z i) y) l
      (𝓝 (LeadingPoly T P.pi F.Q w y)) :=
  leading_limit (polynomial_lead P F T z hb.lim (fun e he => (hz e he).isBigO_one ℝ) y)
    hb (poly_converges P F T z w hz y)

omit [Fintype V] [Fintype X] [DecidableEq X] in
lemma length_limit (z : I → Times V) (w : Times V)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e))) :
    Tendsto (fun i => Length T (z i)) l (𝓝 (Length T w)) :=
  tendsto_finsetSum _ hz

lemma const_limit (z : I → Times V) (w : Times V) (he : Ray l ε) (hb : Ray l β)
    (hr : Tendsto (fun i => ε i / β i) l (𝓝 r))
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e))) :
    Tendsto (fun i => (Score0 P F T (ε i) (scaled (β i) (z i)) - C0 P) / β i) l
      (𝓝 (r * C1 P - ExitRate P.pi F.Q * Length T w)) := by
  have h (g : S) := constant_term (true_constant P he.lim g)
    (fit_constant P F T z hb.lim (fun e h => (hz e h).isBigO_one ℝ) g) he hb
    tendsto_const_nhds ((length_limit T z w hz).const_mul _) (P.positive g) hr
  rw [show C1 P = ∑ g, BaseSlope P g * log (P.pi g) from rfl]
  simp only [Score0,C0,ExitRate,← sum_sub_distrib,sum_div,mul_sum,neg_mul,
    sum_mul,sub_neg_eq_add,← sum_add_distrib]
  exact tendsto_finsetSum _ fun g _ => h g

lemma proxy_limit (z : I → Times V) (w : Times V) (he : Ray l ε) (hb : Ray l β)
    (hr : Tendsto (fun i => ε i / β i) l (𝓝 r)) (hr' : r * log r = 0)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e)))
    (m : I → Pattern X S → ℝ) (u : Pattern X S → ℝ)
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (u y))) (hu : ∀ y, 0 < u y) :
    Tendsto (fun i =>
      (Proxy P F T (ε i) (β i) (scaled (β i) (z i)) (m i) - Center P F T (ε i)) / β i) l
      (𝓝 (r * (C1 P + LogCoeff P u) - ExitRate P.pi F.Q * Length T w)) := by
  have hh := tendsto_finsetSum (VSet X S) fun y hy =>
    rare_term (MinCount T F.Q y) (true_variable P he.lim y ((mem_VSet y).mp hy))
      he hb hr hr' (hm y) (hu y)
  convert (const_limit P F T z w he hb hr hz).add hh using 2
  · simp only [Proxy,Center,K,weighted_sum,sum_sub_distrib,← sum_div,← sum_mul,
      ← mul_sum]
    ring
  · simp only [LogCoeff,weighted_sum,← mul_sum]
    ring

end RareLandscapeProof
