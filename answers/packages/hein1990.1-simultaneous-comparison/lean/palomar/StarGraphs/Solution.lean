module
public import StarGraphs.Main
public section

namespace StarGraphsChallenge
open StarGraphs

theorem blocks_iff {Q A : Type*} [DecidableEq A] (e : Q → A → Q → Prop) (f : Q → Prop) (u : Q) (z : List A) (n : ℕ) :
    Blocks e f u z n ↔ ∃ x w, Walk e u x w ∧ f w ∧ Edit z x n := by
  exact StarGraphs.blocks_iff e f u z n

theorem joint_iff {A : Type*} [DecidableEq A] {k : ℕ} {Q : Fin k → Type*} (e : (i : Fin k) → Q i → A → Q i → Prop)
    (f : (i : Fin k) → Q i → Prop) (u : (i : Fin k) → Q i) (z : List A) (n : ℕ) :
    Joint e f u z n ↔ ∃ d : Fin k → ℕ, (∀ i, Blocks (e i) (f i) (u i) z (d i)) ∧
      n=∑ i,d i := by
  exact StarGraphs.joint_iff e f u z n

theorem joint_minimum {A : Type*} [DecidableEq A] {k : ℕ} {Q : Fin k → Type*}
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop)
    (u : (i : Fin k) → Q i) (z : List A)
    (feasible : ∀ i, ∃ n, Blocks (e i) (f i) (u i) z n) :
    Joint e f u z (∑ i,graphCost (e i) (f i) (u i) z) ∧
      ∀ n, Joint e f u z n → (∑ i,graphCost (e i) (f i) (u i) z) ≤ n := by
  exact StarGraphs.joint_minimum e f u z feasible

theorem progress_rank {k : ℕ} {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (h : (i : Fin k) → Q i → ℕ)
    (topo : ∀ i u a v, e i u a v → h i u < h i v)
    (u v : (i : Fin k) → Q i) (c : A) (d : Fin k → ℕ)
    (b : ∀ i, Block (e i) (u i) c (v i) (d i)) (moves : u≠v) :
    (∑ i,h i (u i)) < ∑ i,h i (v i) := by
  exact StarGraphs.progress_rank e h topo u v c d b moves

theorem optimal_reduced {k : ℕ} (positive : 0<k) {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop)
    (h : (i : Fin k) → Q i → ℕ) (topo : ∀ i u a v, e i u a v → h i u < h i v)
    (u : (i : Fin k) → Q i) (z : List A) (n : ℕ) (j : Joint e f u z n)
    (least : ∀ w t, Joint e f u w t → n ≤ t) : Reduced e f u z n := by
  exact StarGraphs.optimal_reduced positive e f h topo u z n j least

theorem clause_graph (c : Clause) (s : Bool) (z : List Bool) (t : Bool) :
    ClauseRun c s z t ↔ z.length=c.length ∧ t=(s || holds c z) := by
  exact StarGraphs.clause_graph c s z t

theorem clause_distance (c : Clause) (z : List Bool) (hc : nonemptyClause c)
    (len : z.length=c.length) : clauseCost c z = if holds c z then 0 else 1 := by
  exact StarGraphs.clause_distance c z hc len

theorem score_assignment (cs : List Clause) (z : List Bool)
    (valid : ∀ c ∈ cs, nonemptyClause c ∧ z.length=c.length) :
    score cs z = violations cs z := by
  exact StarGraphs.score_assignment cs z valid

theorem wrong_length (cs : List Clause) (n : ℕ) (z : List Bool) (wrong : z.length≠n)
    (valid : ∀ c ∈ cs, nonemptyClause c ∧ c.length=n) : cs.length ≤ score cs z := by
  exact StarGraphs.wrong_length cs n z wrong valid

theorem optimum_iff (c : Clause) (cs : List Clause) (n : ℕ) (z : List Bool)
    (valid : ∀ C ∈ c::cs, nonemptyClause C ∧ C.length=n) :
    (∀ x, score (c::cs) z ≤ score (c::cs) x) ↔
      z.length=n ∧ ∀ x, x.length=n → violations (c::cs) z ≤ violations (c::cs) x := by
  exact StarGraphs.optimum_iff c cs n z valid

theorem zero_iff (c : Clause) (cs : List Clause) (n : ℕ) (z : List Bool)
    (valid : ∀ C ∈ c::cs, nonemptyClause C ∧ C.length=n) :
    score (c::cs) z = 0 ↔ z.length=n ∧ ∀ C ∈ c::cs, holds C z=true := by
  exact StarGraphs.zero_iff c cs n z valid

theorem positive_gap (cs : List Clause) (r n : ℕ) (z : List Bool) (len : z.length=n+1)
    (valid : ∀ C ∈ cs, nonemptyClause C ∧ C.length=n+1) :
    score (padded cs r n) z = r * violations cs z + 1 := by
  exact StarGraphs.positive_gap cs r n z len valid

end StarGraphsChallenge
