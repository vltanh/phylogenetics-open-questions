import Mathlib

namespace OwnedDCM
open scoped BigOperators

structure Graph (J V : Type) where
  children : J → List J
  applyOp : J → List V → V
  level : J → ℕ

def Graph.Acyclic {J V : Type} (D : Graph J V) : Prop :=
  ∀ p, ∀ c ∈ D.children p, D.level c < D.level p

abbrev Slot {J V : Type} (D : Graph J V) := Σ p : J, Fin (D.children p).length

def childOf {J V : Type} (D : Graph J V) (k : Slot D) : J :=
  (D.children k.1).get k.2

structure State {J V : Type} (D : Graph J V) where
  result : J → Option V
  slot : Slot D → Option V

def initial {J V : Type} (D : Graph J V) : State D :=
  ⟨fun _ => none, fun _ => none⟩

def writeSlot {J V : Type} [DecidableEq J] {D : Graph J V}
    (s : State D) (k : Slot D) (v : V) : State D :=
  if (s.slot k).isSome then s else {s with slot := Function.update s.slot k (some v)}

def writeResult {J V : Type} [DecidableEq J] {D : Graph J V}
    (s : State D) (j : J) (v : V) : State D :=
  if (s.result j).isSome then s else {s with result := Function.update s.result j (some v)}

def Filled {J V : Type} {D : Graph J V} (s : State D) (j : J)
    (values : Fin (D.children j).length → V) : Prop :=
  ∀ i, s.slot ⟨j,i⟩ = some (values i)

inductive Step {J V : Type} [DecidableEq J] (D : Graph J V) (epoch : ℕ) :
    State D → State D → Prop
  | deliver {s : State D} (k : Slot D) (v : V) (tag : ℕ)
      (current : tag = epoch) (published : s.result (childOf D k) = some v) :
        Step D epoch s (writeSlot s k v)
  | commit {s : State D} (j : J) (values : Fin (D.children j).length → V)
      (ready : Filled s j values) :
        Step D epoch s (writeResult s j (D.applyOp j (List.ofFn values)))
  | oldEvent (s : State D) (tag : ℕ) (old : tag < epoch) :
        Step D epoch s s

def Reference {J V : Type} (D : Graph J V) (result : J → V) : Prop :=
  ∀ j, result j = D.applyOp j ((D.children j).map result)

def Consistent {J V : Type} {D : Graph J V} (s : State D) (ref : J → V) : Prop :=
  (∀ j v, s.result j = some v → v = ref j) ∧
  ∀ k v, s.slot k = some v → v = ref (childOf D k)

def Fair {J V : Type} {D : Graph J V} (steps : ℕ → State D) : Prop :=
  (∀ k t v, (steps t).result (childOf D k) = some v →
    ∃ u ≥ t, (steps u).slot k = some v) ∧
  ∀ j t values, Filled (steps t) j values →
    ∃ u ≥ t, (steps u).result j = some (D.applyOp j (List.ofFn values))

structure Dependency (J : Type) where
  child : J
  parent : J
  demandBytes : ℕ
  resultBytes : ℕ

def Dependency.volume {J : Type} (e : Dependency J) : ℕ :=
  e.demandBytes + e.resultBytes

def cutVolume {J : Type} {P : ℕ} (owner : J → Fin P) (E : List (Dependency J)) : ℕ :=
  (E.map (fun e => if owner e.child ≠ owner e.parent then e.volume else 0)).sum

def rankTraffic {J : Type} {P : ℕ} (owner : J → Fin P) (E : List (Dependency J))
    (rank : Fin P) : ℕ :=
  (E.map (fun e => if owner e.child ≠ owner e.parent ∧
      (owner e.child = rank ∨ owner e.parent = rank) then e.volume else 0)).sum

def taskWeight {J : Type} [DecidableEq J] (E : List (Dependency J)) (j : J) : ℕ :=
  (E.map (fun e => (if e.child = j then e.volume else 0) +
      (if e.parent = j then e.volume else 0))).sum

def chooseScore (left right : ℕ × ℕ) : ℕ × ℕ :=
  if left.1 < right.1 ∨ (left.1 = right.1 ∧ left.2 ≤ right.2) then left else right

def combClades {J : Type} [DecidableEq J] (base : J) (xs : List J) : List (Finset J) :=
  xs.scanl (fun old x => insert x old) ({base} : Finset J)

end OwnedDCM

namespace OwnedDCMChallenge



open OwnedDCM

open scoped BigOperators


theorem committed_values_are_reference {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (epoch : ℕ) (s : State D) (ref : J → V)
    (h : Reference D ref)
    (trace : Relation.ReflTransGen (Step D epoch) (initial D) s) :
    Consistent s ref := by
  sorry

theorem fair_epoch_completion {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (epoch : ℕ) (f : ℕ → State D) (ref : J → V)
    (acyclic : D.Acyclic) (h : Reference D ref)
    (start : f 0 = initial D) (step : ∀ t, Step D epoch (f t) (f (t+1)))
    (progress : Fair f) (j : J) :
    ∃ t, (f t).result j = some (ref j) := by
  sorry

theorem duplicate_slot_idempotent {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (s : State D) (k : Slot D) (a b : V) :
    writeSlot (writeSlot s k a) k b = writeSlot s k a := by
  sorry

theorem cut_traffic_conservation {J : Type} {P : ℕ}
    (o : J → Fin P) (E : List (Dependency J)) :
    (∑ rank : Fin P, rankTraffic o E rank) = 2 * cutVolume o E := by
  sorry

theorem owner_incidence_bound {J : Type} [Fintype J] [DecidableEq J] {P : ℕ}
    (o : J → Fin P) (E : List (Dependency J)) (rank : Fin P) :
    rankTraffic o E rank ≤ ∑ v : J, if o v = rank then taskWeight E v else 0 := by
  sorry

theorem numeric_portfolio_associative (a b c : ℕ × ℕ) :
    chooseScore (chooseScore a b) c = chooseScore a (chooseScore b c) := by
  sorry

theorem private_comb_distinguishes_order {J : Type} [DecidableEq J]
    (base : J) (xs ys : List J)
    (xu : xs.Nodup) (yu : ys.Nodup) (xb : base ∉ xs) (yb : base ∉ ys)
    (same : combClades base xs = combClades base ys) : xs = ys := by
  sorry

theorem transcript_capacity (m bits : ℕ)
    (encode : Equiv.Perm (Fin m) → Fin (2^bits))
    (h : Function.Injective encode) :
    m.factorial ≤ 2^bits := by
  sorry

end OwnedDCMChallenge
