module
public import Mathlib
@[expose] public noncomputable section
namespace GallSampler

abbrev Arcs := Finset (ℕ × ℕ)

def parents (E : Arcs) (v : ℕ) := (E.filter (fun e => e.2 = v)).image Prod.fst
def kids (E : Arcs) (v : ℕ) := (E.filter (fun e => e.1 = v)).image Prod.snd

/-- Topologically numbered vertices and the bijection from X to the labelled leaves. -/
structure Network (X : Finset ℕ) where
  verts : Finset ℕ
  arcs : Arcs
  root : ℕ
  lab : ℕ → ℕ
  root_mem : root ∈ verts
  endpoints : ∀ e ∈ arcs, e.1 ∈ verts ∧ e.2 ∈ verts ∧ e.1 < e.2
  root_degree : (parents arcs root).card = 0 ∧ (kids arcs root).card = 2
  label_inj : Set.InjOn lab (X : Set ℕ)
  leaf_degree : ∀ x ∈ X, lab x ∈ verts ∧ (parents arcs (lab x)).card = 1 ∧ (kids arcs (lab x)).card = 0
  internal_degree : ∀ v ∈ verts, v ≠ root → v ∉ X.image lab →
    ((parents arcs v).card = 1 ∧ (kids arcs v).card = 2) ∨
    ((parents arcs v).card = 2 ∧ (kids arcs v).card = 1)

def reach (E : Arcs) := Relation.ReflTransGen (fun u v : ℕ => (u,v) ∈ E)

def connectedOn (E : Arcs) (B : Finset ℕ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, Relation.ReflTransGen
    (fun a b : ℕ => a ∈ B ∧ b ∈ B ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)) u v

def capped {X : Finset ℕ} (N : Network X) (k : ℕ) : Prop :=
  ∀ B ⊆ N.verts, 3 ≤ B.card → connectedOn N.arcs B →
    (∀ v ∈ B, connectedOn N.arcs (B.erase v)) →
      (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

/-- Two branches from t to h can meet only at their endpoints. -/
def splitsTo (E : Arcs) (t h : ℕ) : Prop :=
  ∃ l r : List ℕ, l ≠ r ∧ l.head? = some t ∧ r.head? = some t ∧
    l.getLast? = some h ∧ r.getLast? = some h ∧ t ≠ h ∧
    List.IsChain (fun a b => (a,b) ∈ E) l ∧ List.IsChain (fun a b => (a,b) ∈ E) r ∧
    ∀ z ∈ l, z ∈ r → z = t ∨ z = h

/-- Directed restriction R(side;bottom) in the cycle test of the paper. -/
def retPair {X : Finset ℕ} (N : Network X) (side bottom : ℕ) : Prop :=
  ∃ t ∈ N.verts, ∃ h ∈ N.verts, splitsTo N.arcs t h ∧
    reach N.arcs h (N.lab bottom) ∧ reach N.arcs t (N.lab side) ∧
    ¬ reach N.arcs h (N.lab side)

noncomputable def binets {X : Finset ℕ} (N : Network X) : ℕ := by
  classical
  exact ((X ×ˢ X).filter (fun p => retPair N p.1 p.2)).card

def retics {X : Finset ℕ} (N : Network X) : ℕ :=
  (N.verts.filter (fun v => (parents N.arcs v).card = 2)).card

def W (n r b : ℕ) := {N : Network (Finset.range n) // capped N 1 ∧ retics N = r ∧ binets N = b}

def iso {n r b : ℕ} (A B : W n r b) : Prop :=
  ∃ e : Equiv.Perm ℕ, A.val.verts.image e = B.val.verts ∧ e A.val.root = B.val.root ∧
    A.val.arcs.image (fun p => (e p.1, e p.2)) = B.val.arcs ∧
    ∀ x < n, e (A.val.lab x) = B.val.lab x

def classCount (n r b : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then (if r = 0 ∧ b = 0 then 1 else 0)
  else Nat.card (Quot (@iso n r b))

abbrev Counts := ℕ → ℕ → ℕ → ℕ

/-- Counts two ordered factors on an ordered split of an n-element label set. -/
def productCount (F G : Counts) (n a r b : ℕ) : ℕ :=
  n.choose a * ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (b+1),
    F a i j * G (n-a) (r-i) (b-j)

def unitCount (r b : ℕ) : ℕ := if r = 0 ∧ b = 0 then 1 else 0

/-- Three tables in growth order per n: networks, sequences and ordered pairs of sequences. -/
def recurrence (A S Q : Counts) : Prop :=
  (∀ r b, A 0 r b = 0 ∧ A 1 r b = unitCount r b ∧ S 0 r b = unitCount r b ∧
    Q 0 r b = unitCount r b) ∧
  (∀ n r b, 2 ≤ n → 2 * A n r b =
    ∑ a ∈ Finset.Ico 1 n, (productCount A A n a r b +
      if 0 < r ∧ a*(n-a) ≤ b then productCount A Q n a (r-1) (b-a*(n-a)) else 0)) ∧
  (∀ n r b, 0 < n → S n r b = ∑ a ∈ Finset.Icc 1 n, productCount A S n a r b) ∧
  (∀ n r b, 0 < n → Q n r b = ∑ a ∈ Finset.Icc 0 n, productCount S S n a r b)

/-- Mixing exact integer masses assigned to supported strata, before the uniform
draw inside the selected stratum. The natural probability denominator is rational. -/
def pointMass (A : Counts) (n : ℕ) (weight : ℕ × ℕ → ℕ)
    (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ) : ℚ :=
  if s ∈ support then
    (weight s : ℚ) / ((∑ t ∈ support, weight t : ℕ) * (A n s.1 s.2 : ℚ))
  else 0


/-- Derivation of a fixed sampled object. At a binary production z is the parent
stratum count, c counts choices for the labelled split, and m counts root
orientations erased (two for network heads, one for lists and ordered pairs).
The caller supplies these values from the coefficient tables. -/
inductive Trace where
  | atom
  | join (z c m : ℕ+) (left right : Trace)

def Trace.count : Trace → ℕ
  | .atom => 1
  | .join z _ _ _ _ => (z : ℕ)

def Trace.prob : Trace → ℚ
  | .atom => 1
  | .join z c m l r =>
    let choices : ℚ := (c : ℕ)
    let multi : ℚ := (m : ℕ)
    let parent : ℚ := (z : ℕ)
    multi * ((choices * l.count * r.count) / (multi * parent)) *
      (1 / choices) * l.prob * r.prob

end GallSampler

namespace GallSamplerChallenge
open GallSampler

theorem counts_networks {A S Q : Counts} (h : recurrence A S Q) (n r b : ℕ) :
    A n r b = classCount n r b := by
  sorry

theorem counts_exist : ∃ A S Q : Counts, recurrence A S Q := by
  sorry

theorem uniform_quotient {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (f : D → C) (m : ℕ) (hm : 0 < m)
    (hf : ∀ c, Nat.card {d : D // f d = c} = m) (c : C) :
    (Nat.card {d : D // f d = c} : ℚ) / Fintype.card D = 1 / (Fintype.card C : ℚ) := by
  sorry

theorem trace_uniform (t : Trace) : t.prob = 1 / (t.count : ℚ) := by
  sorry

theorem stratum_mass {A S Q : Counts} (h : recurrence A S Q) (n : ℕ)
    (weight : ℕ × ℕ → ℕ) (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ)
    (hs : s ∈ support) (hw : ∀ t ∈ support, 0 < weight t ∧ 0 < A n t.1 t.2) :
    (classCount n s.1 s.2 : ℚ) * pointMass A n weight support s =
      (weight s : ℚ) / (∑ t ∈ support, weight t : ℕ) := by
  sorry

end GallSamplerChallenge
