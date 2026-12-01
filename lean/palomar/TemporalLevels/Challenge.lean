module
public import Mathlib
public noncomputable section

namespace TemporalLevels

abbrev D (n : ℕ) := Fin n → Fin n → Prop
abbrev Pt := ℝ × ℝ
variable {n : ℕ}

def ins (d : D n) (v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun u => d u v
def outs (d : D n) (v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (d v)
def acyclic (d : D n) := ∃ f : Fin n → ℕ, ∀ u v, d u v → f u < f v
def binary (d : D n) : Prop :=
  acyclic d ∧ ∃ r, (ins d r).card = 0 ∧ ((outs d r).card = 2 ∨ n = 1) ∧
    ∀ v, v ≠ r → (((ins d v).card = 1 ∧ ((outs d v).card = 0 ∨ (outs d v).card = 2)) ∨
      ((ins d v).card = 2 ∧ (outs d v).card = 1))
def treeChild (d : D n) := ∀ u, (outs d u).Nonempty → ∃ v, d u v ∧ (ins d v).card = 1
def noShortcuts (d : D n) := ∀ u v, d u v →
  ¬ ∃ w, d u w ∧ Relation.TransGen d w v
def leafCount (d : D n) := (Finset.univ.filter fun v => (outs d v).card = 0).card
def clock (d : D n) (t : Fin n → ℝ) : Prop :=
  ∀ a b, d a b → if 2 ≤ (ins d b).card then t a = t b else t a < t b
def g (d : D n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (d a b ∨ d b a)
  symm := fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩
  loopless := fun _ h => h.1 rfl
def isBlockPart (d : D n) (s : Finset (Fin n)) :=
  3 ≤ s.card ∧ ((g d).induce (s : Set (Fin n))).Connected ∧
    ∀ v ∈ s, ((g d).induce {x | x ∈ s ∧ x ≠ v}).Connected
def levelLE (d : D n) (k : ℕ) :=
  ∀ s : Finset (Fin n), isBlockPart d s → (s.filter fun v => 2 ≤ (ins d v).card).card ≤ k

structure Drawing (n : ℕ) where
  pos : Fin n → Pt
  edge : Fin n → Fin n → ℝ → Pt

def planar (d : D n) (p : Drawing n) : Prop :=
  Function.Injective p.pos ∧
  (∀ a b, d a b → ContinuousOn (p.edge a b) (Set.Icc 0 1) ∧
      Set.InjOn (p.edge a b) (Set.Icc 0 1) ∧ p.edge a b 0 = p.pos a ∧ p.edge a b 1 = p.pos b) ∧
  (∀ a b, d a b → ∀ s ∈ Set.Ioo 0 1, ∀ v, p.edge a b s ≠ p.pos v) ∧
  (∀ a b c e, d a b → d c e → (a,b) ≠ (c,e) → ∀ s ∈ Set.Ioo 0 1,
      ∀ q ∈ Set.Ioo 0 1, p.edge a b s ≠ p.edge c e q)
def timed (d : D n) (t : Fin n → ℝ) (p : Drawing n) :=
  planar d p ∧ (∀ v, (p.pos v).2 = t v) ∧ ∀ a b, d a b →
    if t a = t b then ∀ s ∈ Set.Icc 0 1, (p.edge a b s).2 = t a
    else StrictMonoOn (fun s => (p.edge a b s).2) (Set.Icc 0 1)
def straight (x t : Fin n → ℝ) : Drawing n where
  pos v := (x v,t v)
  edge a b s := ((1-s)*x a+s*x b,(1-s)*t a+s*t b)

inductive Slot (n : ℕ) where
| vertex (v : Fin n)
| dummy (a b : Fin n) (h : ℕ)
deriving DecidableEq

def present (d : D n) (l : Fin n → ℕ) (h : ℕ) : Slot n → Prop
  | .vertex v => l v = h
  | .dummy a b j => d a b ∧ j = h ∧ l a < h ∧ h < l b

def atRow (l : Fin n → ℕ) (a b : Fin n) (h : ℕ) : Slot n :=
  if h = l a then .vertex a else if h = l b then .vertex b else .dummy a b h

def orders (d : D n) (l : Fin n → ℕ) : Prop :=
  ∃ x : Slot n → ℕ,
  (∀ h, Set.InjOn x {s | present d l h s}) ∧
  (∀ a b, d a b → l a = l b → ∀ s, present d l (l a) s →
    ¬ (min (x (.vertex a)) (x (.vertex b)) < x s ∧ x s < max (x (.vertex a)) (x (.vertex b)))) ∧
  ∀ a b c e h, d a b → d c e → l a ≤ h → h < l b → l c ≤ h → h < l e →
    x (atRow l a b h) < x (atRow l c e h) →
    x (atRow l a b (h+1)) ≤ x (atRow l c e (h+1))

def mandatory (d : D n) (a b : Fin n) :=
  (d a b ∧ 2 ≤ (ins d b).card) ∨ (d b a ∧ 2 ≤ (ins d a).card)
def separated (d : D n) (l : Fin n → ℕ) :=
  ∀ a b, l a = l b ↔ Relation.ReflTransGen (mandatory d) a b

def theta : D 15 := fun u v => (u.val,v.val) ∈
  [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(5,7),(4,8),(6,8),
   (3,9),(4,10),(5,11),(6,12),(7,13),(8,14)]
def goodOrder (t : Fin 15 → ℝ) : Prop :=
  (t 7 < t 8 ∧ t 9 < t 8 ∧ t 11 < t 8 ∧ t 13 < t 8) ∨
  (t 8 < t 7 ∧ t 10 < t 7 ∧ t 12 < t 7 ∧ t 14 < t 7)
def contemporaneous (d : D n) (t : Fin n → ℝ) :=
  ∀ a b, (outs d a).card = 0 → (outs d b).card = 0 → t a = t b

end TemporalLevels

namespace TemporalLevelsChallenge
open TemporalLevels Filter Topology
open scoped BigOperators

theorem fixedTracks (d : D n) (l : Fin n → ℕ) (dag : acyclic d)
    (rises : ∀ a b, d a b → l a ≤ l b) :
    (∃ p, timed d (fun v => (l v : ℝ)) p) ↔ orders d l := by
  sorry

theorem quotientClock (d : D n) :
    (∃ t, clock d t) ↔ ∃ l : Fin n → ℕ, separated d l ∧ clock d (fun v => (l v : ℝ)) := by
  sorry

theorem searchClocks (d : D n) (dag : acyclic d) :
    (∃ t p, clock d t ∧ timed d t p) ↔
    ∃ l : Fin n → ℕ, separated d l ∧ clock d (fun v => (l v : ℝ)) ∧ orders d l := by
  sorry

theorem releaseTimes (d : D n) (dag : acyclic d) (t : Fin n → ℝ) (p : Drawing n)
    (fits : timed d t p) : ∃ q, planar d q ∧ ∀ a b, d a b →
    StrictMonoOn (fun s => (q.edge a b s).2) (Set.Icc 0 1) := by
  sorry

theorem universalLevelOne (d : D n) (bin : binary d) (level : levelLE d 1) :
    ∃ x : Fin n → ℕ, (∀ v, x v ≤ 4 * leafCount d) ∧
      ∀ t : Fin n → ℝ, clock d t → timed d t (straight (fun v => (x v : ℝ)) t) := by
  sorry

theorem thetaClass : binary theta ∧ treeChild theta ∧ noShortcuts theta ∧
    leafCount theta = 6 ∧ levelLE theta 2 ∧ ¬ levelLE theta 1 := by
  sorry

theorem thetaClock (t : Fin 15 → ℝ) (fits : clock theta t) :
    (∃ p, timed theta t p) ↔ goodOrder t := by
  sorry

theorem thetaStraight (t : Fin 15 → ℝ) (fits : clock theta t) (ok : goodOrder t) :
    ∃ x : Fin 15 → ℝ, timed theta t (straight x t) := by
  sorry

theorem thetaBoundary : (∃ t x, clock theta t ∧ timed theta t (straight x t)) ∧
    (∀ t, clock theta t → contemporaneous theta t → ¬ ∃ p, timed theta t p) := by
  sorry
end TemporalLevelsChallenge
