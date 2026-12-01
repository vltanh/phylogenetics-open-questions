module
public import Mathlib
public noncomputable section

namespace MetricNetwork

abbrev G (n : ℕ) := SimpleGraph (Fin n)
abbrev Digraph (n : ℕ) := Fin n → Fin n → Prop
abbrev W (n : ℕ) := Fin n → Fin n → ℝ
abbrev Pt := ℝ × ℝ
variable {n : ℕ}
def under (d : Digraph n) : G n where
  Adj a b := a≠b ∧ (d a b ∨ d b a)
  symm := fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩
  loopless := fun _ h => h.1 rfl
def outs (d : Digraph n) (a : Fin n) : Finset (Fin n) := by classical exact Finset.univ.filter (d a)
def ins (d : Digraph n) (a : Fin n) : Finset (Fin n) := by classical exact Finset.univ.filter fun b => d b a
def network (d : Digraph n) : Prop :=
  (∃ rank : Fin n → ℕ, ∀ a b, d a b → rank a < rank b) ∧
  (∃! a, (ins d a).card=0) ∧ ∀ a, ¬ ((ins d a).card=1 ∧ (outs d a).card=1)
def nsinks (d : Digraph n) := (Finset.univ.filter fun a => (outs d a).card=0).card
def threeConnected (g : G n) : Prop :=
  4 ≤ n ∧ ∀ f : Finset (Fin n), f.card ≤ 2 → (g.induce {v | v ∉ f}).Connected
def lengths (g : G n) (w : W n) := ∀ a b, g.Adj a b → 0 < w a b ∧ w a b=w b a
def seg (a b : Pt) (s : ℝ) : Pt := ((1-s)*a.1+s*b.1,(1-s)*a.2+s*b.2)
def sq (a b : Pt) : ℝ := (a.1-b.1)^2+(a.2-b.2)^2
def verticesOK (g : G n) (w : W n) (p : Fin n → Pt) : Prop :=
  Function.Injective p ∧ ∀ a b, g.Adj a b → sq (p a) (p b)=(w a b)^2
def fits (g : G n) (w : W n) (p : Fin n → Pt) : Prop :=
  verticesOK g w p ∧
  (∀ a b, g.Adj a b → ∀ c, c≠a → c≠b → ∀ s ∈ Set.Icc 0 1, p c ≠ seg (p a) (p b) s) ∧
  ∀ a b c e, g.Adj a b → g.Adj c e → a<b → c<e → (a,b)≠(c,e) →
    ∀ s ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioo 0 1, seg (p a) (p b) s ≠ seg (p c) (p e) t
def ordinary (g : G n) (w : W n) := ∃ p, fits g w p
def upward (d : Digraph n) (w : W n) := ∃ p, fits (under d) w p ∧ ∀ a b, d a b → (p a).2 < (p b).2
def sep (a b c d : Pt) : Prop := ∃ h k z : ℝ,
  h*a.1+k*a.2 < z ∧ h*b.1+k*b.2 < z ∧ z < h*c.1+k*c.2 ∧ z < h*d.1+k*d.2
def differentRay (v a b : Pt) : Prop :=
  (a.1-v.1)*(b.2-v.2) ≠ (b.1-v.1)*(a.2-v.2) ∨ (a.1-v.1)*(b.1-v.1)+(a.2-v.2)*(b.2-v.2)<0
def algebraic (g : G n) (w : W n) (p : Fin n → Pt) : Prop :=
  verticesOK g w p ∧
  (∀ a b c, g.Adj a b → c≠a → c≠b → sep (p a) (p b) (p c) (p c)) ∧
  (∀ a b c e, g.Adj a b → g.Adj c e → a≠c → a≠e → b≠c → b≠e → sep (p a) (p b) (p c) (p e)) ∧
  ∀ v a b, g.Adj v a → g.Adj v b → a≠b → differentRay (p v) (p a) (p b)
def edges (g : G n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1<e.2 ∧ g.Adj e.1 e.2
def next {k : ℕ} (i : Fin k) : Fin k := ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def cycle {k : ℕ} (g : G n) (f : Fin k → Fin n) :=
  3 ≤ k ∧ Function.Injective f ∧ ∀ i, g.Adj (f i) (f (next i))
def triangles (g : G n) (r : ℕ) (a : Fin r → Fin 3 → Fin n) :=
  (∀ i, cycle g (a i)) ∧ Function.Injective (fun p : Fin r × Fin 3 => a p.1 p.2)
def triangleCactus (g : G n) : Prop :=
  (∀ k (a : Fin k → Fin n), cycle g a → k=3) ∧
  ∀ a b : Fin 3 → Fin n, cycle g a → cycle g b →
    Set.range a = Set.range b ∨ Disjoint (Set.range a) (Set.range b)
def binary (d : Digraph n) := ∀ v, let pair := ((ins d v).card,(outs d v).card)
  pair=(0,2) ∨ pair=(1,2) ∨ pair=(2,1) ∨ pair=(1,0)
def treeChild (d : Digraph n) := ∀ v, (outs d v).Nonempty → ∃ u ∈ outs d v, (ins d u).card=1

end MetricNetwork

namespace MetricNetworkChallenge
open MetricNetwork Filter Topology
open scoped BigOperators

theorem unchangedGraphReduction {n : ℕ} (g : G n) (hc : threeConnected g)
    (hn : ∃ u t, u≠t ∧ ¬ g.Adj u t) :
    ∃ d : Digraph n, network d ∧ nsinks d=2 ∧ under d=g ∧
      (ordinary g (fun _ _ => 1) ↔ ordinary (under d) (fun _ _ => 1)) := by
  sorry

theorem polynomialConstraints {n : ℕ} (g : G n) (w : W n) (hw : lengths g w) (p : Fin n → Pt) :
    fits g w p ↔ algebraic g w p := by
  sorry

theorem upwardPolynomialConstraints {n : ℕ} (d : Digraph n) (w : W n) (hw : lengths (under d) w) :
    upward d w ↔ ∃ p, algebraic (under d) w p ∧ ∀ a b, d a b → (p a).2<(p b).2 := by
  sorry

theorem treeLengths {n : ℕ} (d : Digraph n) (hd : network d) (ht : (under d).IsTree)
    (w : W n) (hw : lengths (under d) w) : upward d w := by
  sorry

theorem oneCycle {n k : ℕ} (g : G n) (h : g.Connected) (he : (edges g).card=n)
    (f : Fin k → Fin n) (hf : cycle g f) (w : W n) (hw : lengths g w) :
    ordinary g w ↔ ∀ i, 2*w (f i) (f (next i)) < ∑ j, w (f j) (f (next j)) := by
  sorry

theorem trianglePacking {n r : ℕ} (g : G n) (h : g.Connected) (a : Fin r → Fin 3 → Fin n)
    (ha : triangles g r a) (v : Fin n) (D : ℕ) (hd : ∀ i j, g.dist v (a i j) ≤ D)
    (hf : ordinary g (fun _ _ => 1)) : (r:ℝ)*Real.sqrt 3/4 ≤ Real.pi*(D:ℝ)^2 := by
  sorry

theorem binaryCactusFailure : ∃ n (d : Digraph n), network d ∧ binary d ∧ treeChild d ∧
    triangleCactus (under d) ∧ ¬ ordinary (under d) (fun _ _ => 1) := by
  sorry

theorem upwardDifference : ∃ n (d : Digraph n), network d ∧ binary d ∧
    (edges (under d)).card=n ∧ ordinary (under d) (fun _ _ => 1) ∧
    ¬ upward d (fun _ _ => 1) := by
  sorry
end MetricNetworkChallenge
