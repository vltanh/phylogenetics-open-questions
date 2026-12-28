module

public import GTRQuarnets.Pruning
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem Population.cycle_model {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    {u w v z : Y} (g : S.prunedCycle pi K u w v z) (i : Mode d) (hi : i ≠ 0) :
    CyclePairs (S.pair phi i) u w v z := by
  obtain ⟨x,y,t,b,c,A,B,s,lo,up,h₁,h₂,h₃,h₄,h₅,h₆⟩ := g
  simp only [Route.spectrum _ ke, product_spectrum h,
    mixed_spectrum pi phi _ _ lo up] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨(x.arm r).val i, (y.arm r).val i, (t.arm r).val i, (b.arm r).val i,
    (c.arm r).val i, s * (A.arm r).val i, (1 - s) * (B.arm r).val i,
    (x.arm r).pos i, (y.arm r).pos i, (t.arm r).pos i, (b.arm r).pos i, b.strict r i hi,
    (c.arm r).pos i, c.strict r i hi, mul_pos lo ((A.arm r).pos i),
    mul_pos (sub_pos.mpr up) ((B.arm r).pos i),
    pair_coefficient h _ h₁ i, pair_coefficient h _ h₂ i, pair_coefficient h _ h₃ i,
    ?_, ?_, ?_⟩
  · rw [pair_coefficient h _ h₄ i]
    simp only [Arm.comp, Arm.mix]
    ring
  · rw [pair_coefficient h _ h₅ i]
    simp only [Arm.comp, Arm.mix]
    ring
  · rw [pair_coefficient h _ h₆ i]
    simp only [Arm.comp, Arm.mix]
    ring

theorem View.to_modes {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (V : View Y) (g : V.generates pi K S) : V.Fits pi phi S := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c h₁
    exact Population.model_three h ke (g.1 a b c h₁)
  · intro a b c e h₁ h₂ h₃ h₄ h₅
    exact Population.model_four h ke (g.2.1 a b c e h₁ h₂ h₃ h₄ h₅)
  · intro a b c e h₁ h₂ h₃
    exact Population.cycle_model h ke (g.2.2 a b c e h₁ h₂ h₃)

variable {I J : Type}

/-- Pointwise identification from the stationary displayed-tree marginal laws.
The stationary distribution, edge family and original mode bases may all differ. -/
theorem gtr_identification [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (S : Population X Y Ω) (g : G.GTR S d) (f : H.GTR S d) :
    G.Isomorphic H := by
  obtain ⟨pi,K,⟨p,r,h,_,ke⟩,m,pairs,localG⟩ := g
  obtain ⟨rho,L,⟨q,s,hq,_,le⟩,n,pairs',localH⟩ := f
  obtain ⟨i⟩ := G.internal
  obtain ⟨a,b,_,ab,_⟩ := (G.view i).branching
  have eq := Population.marginal_unique (m a) (n a)
  subst rho
  obtain ⟨u,hu⟩ := pairs a b ((G.view i).neq ab)
  obtain ⟨v,hv⟩ := pairs' a b ((G.view i).neq ab)
  have obs := Population.pair_unique hq.1 hv hu
  rw [v.spectrum (r := s.channels) le, u.spectrum (r := r.channels) ke] at obs
  obtain ⟨s',_,hs⟩ := shared_basis hq v.law s h (u.arm r.channels).val obs
  have diag (t : ℝ) : L t = kernel pi p (s'.edge t).val := (le t).trans (hs t)
  exact level_one_identification hd h G H S
    (fun i => View.to_modes (r := r.channels) h ke (G.view i) (localG i))
    (fun j => View.to_modes (r := s'.channels) h diag (H.view j) (localH j))

theorem pruned_split {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    {a b c e : Y} (g : S.prunedFour pi K a b c e) :
    S.allows pi phi a b c e ∧ ¬ EdgeTest (S.four phi a c b e) ∧ ¬ EdgeTest (S.four phi a e b c) :=
  S.local_split hd h (Population.model_four h ke g)

theorem pruned_sectors {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    {v : View Y} (g : v.generates pi K S) {a b c : Y} (centre : v.three a b c) (x y : Y) :
    v.same x y ↔ S.together pi phi a b c x y :=
  sectors_recovered hd h (v.to_modes h ke g) centre x y

theorem pruned_median {S : Population X Y Ω} {K L : Family X} {r s : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (le : ∀ t, L t = kernel pi phi (s.edge t).val)
    {v w : View Y} (g : v.generates pi K S) (f : w.generates pi L S)
    {a b c : Y} (t : v.three a b c) (u : w.three a b c) : v.Matches w :=
  View.common_median hd h (v.to_modes h ke g) (w.to_modes h le f) t u

theorem tree_separation [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (tree : ∀ j, ¬ (H.view j).cycle) (cycle : ∃ i, (G.view i).cycle)
    (S : Population X Y Ω) (g : G.GTR S d) : ¬ H.GTR S d := by
  intro f
  obtain ⟨iso,_,marks,_⟩ := gtr_identification hd G H S g f
  obtain ⟨i,hi⟩ := cycle
  exact tree (iso i) ((marks i).mp hi)

end GTRQuarnets
