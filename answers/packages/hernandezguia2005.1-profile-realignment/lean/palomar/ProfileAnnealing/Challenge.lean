import Mathlib

set_option autoImplicit false

namespace ProfileAnnealingChallenge

open scoped BigOperators

inductive Kind where
  | neither
  | first
  | second
  | both
  deriving DecidableEq, BEq

def kind (a b : Bool) : Kind :=
  match a, b with
  | false, false => .neither
  | true, false => .first
  | false, true => .second
  | true, true => .both

inductive Run where
  | none
  | firstShort
  | firstLong
  | secondShort
  | secondLong
  deriving DecidableEq, BEq

def pending (t : Run) : ℕ :=
  if t = .firstShort ∨ t = .secondShort then 1 else 0

def advance (t : Run) : Kind → Run × ℕ
  | .neither => (t, 0)
  | .both => (.none, pending t)
  | .first => if t = .firstShort ∨ t = .firstLong then (.firstLong, 0) else
      (.firstShort, pending t)
  | .second => if t = .secondShort ∨ t = .secondLong then (.secondLong, 0) else
      (.secondShort, pending t)

def lastRun (z : Run) (xs : List Kind) : Run :=
  xs.foldl (fun t k => (advance t k).1) z

def charges (z : Run) : List Kind → ℕ
  | [] => pending z
  | k :: ks => (advance z k).2 + charges (advance z k).1 ks

def visible (x : List Kind) : List Kind := x.filter (· != .neither)

def singletonScan (previous : Option Kind) : List Kind → ℕ
  | [] => 0
  | k :: ks => (if (k = .first ∨ k = .second) ∧ previous ≠ some k ∧
      ks.head? ≠ some k then 1 else 0) + singletonScan (some k) ks

def isolated (xs : List Kind) : ℕ := singletonScan none (visible xs)

inductive Step where
  | first
  | second
  | both
  deriving DecidableEq, BEq, Fintype

def takeFirst : Step → Bool
  | .second => false
  | _ => true

def takeSecond : Step → Bool
  | .first => false
  | _ => true

def oneIf (x : Bool) : ℕ := if x then 1 else 0

def takes (xs : List Step) (side : Step → Bool) : ℕ :=
  (xs.map (oneIf ∘ side)).sum

def pairTrace (U V : ℕ → Bool) : List Step → ℕ → ℕ → List Kind
  | [], _, _ => []
  | s :: ss, i, j => kind (takeFirst s && U i) (takeSecond s && V j) ::
      pairTrace U V ss (i + oneIf (takeFirst s)) (j + oneIf (takeSecond s))

abbrev Marker := ℕ × Bool

def history (steps : List Step) : ℕ × List Marker :=
  steps.foldl (fun st s =>
    let j := st.1 + oneIf (takeSecond s)
    (j, if takeFirst s then (j, takeSecond s) :: st.2.take 1 else st.2)) (0, [])

def nongaps (mask : ℕ → Bool) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, oneIf (mask i)

def reconstructed (mask : ℕ → Bool) (j : ℕ) (recent : List Marker) : Run :=
  let finish := (recent.headD (0, false)).1
  let trailing := nongaps mask finish j
  if 0 < trailing then (if trailing = 1 then .secondShort else .secondLong)
  else match recent with
    | [] => .none
    | (b, r) :: older =>
      if r && mask (b-1) then .none
      else match older with
        | [] => .firstShort
        | (a, m) :: _ =>
          if nongaps mask a (b-oneIf r) = 0 ∧ (m = false ∨ mask (a-1) = false)
          then .firstLong else .firstShort

def classSize {n k : ℕ} (cls : Fin n → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun x => cls x = i)).card

noncomputable def flow (β η e₁ e₂ p₁ p₂ z : ℝ) : ℝ :=
  Real.exp (-β*e₁) * p₁ * Real.exp (-η*e₂) / z *
    min 1 ((p₂/p₁) * Real.exp (-(β-η)*(e₂-e₁)))

noncomputable def transferEnergy (q : ℕ) (u v e : ℝ) (t : ℕ) : ℝ :=
  t*u + ((q-t : ℕ) : ℝ)*v + e*t*((q-t : ℕ) : ℝ)

abbrev Row (L : Type) := List (Option L)
abbrev Alignment (L : Type) (D : ℕ) := List (Fin D → Option L)

def ungap {L : Type} (x : Row L) : List L := x.filterMap id

def projection {L : Type} {D : ℕ} (s : Fin D → Bool) (A : Alignment L D) :
    List (Fin D → Option L) := by
  classical
  exact (A.map (fun c i => if s i then c i else none)).filter
    (fun c => decide (∃ i, c i ≠ none))

def valid {L : Type} {D : ℕ} (words : Fin D → List L) (A : Alignment L D) : Prop :=
  (∀ col ∈ A, ∃ j, col j ≠ none) ∧
    ∀ i, ungap (A.map fun c => c i) = words i

def pairedVisible {L : Type} (u v : Row L) : List (Option L × Option L) :=
  (u.zip v).filter (fun ab => ab.1.isSome || ab.2.isSome)

noncomputable def baseCost {L : Type} (subst : L → L → ℝ) (gap : ℝ) :
    Option L × Option L → ℝ
  | (some a, some b) => subst a b
  | (none, none) => 0
  | _ => gap

noncomputable def pairScore {L : Type} (subst : L → L → ℝ) (gap δ : ℝ)
    (u v : Row L) : ℝ :=
  let pairs := pairedVisible u v
  (pairs.map (baseCost subst gap)).sum +
    δ * isolated (pairs.map fun ab => kind ab.1.isSome ab.2.isSome)

noncomputable def score {L : Type} {D : ℕ} (subst : L → L → ℝ) (gap δ : ℝ)
    (A : Alignment L D) : ℝ := by
  classical
  exact ∑ i : Fin D, ∑ j : Fin D, if i < j then
    pairScore subst gap δ (A.map fun c => c i) (A.map fun c => c j) else 0

def selfOptimal {L : Type} (subst : L → L → ℝ) (gap δ : ℝ) (x : List L) : Prop :=
  ∀ u v : Row L, u.length = v.length → ungap u = x → ungap v = x →
    pairScore subst gap δ (x.map some) (x.map some) ≤ pairScore subst gap δ u v

def allows {L : Type} {D : ℕ} (words : Fin D → List L) (x : List L)
    (A B : Alignment L D) : Prop :=
  ∃ s : Fin D → Bool,
    ((∃ i, ∀ j, s j = decide (i = j)) ∨ (∀ j, s j = true ↔ words j = x)) ∧
    projection s A = projection s B ∧
    projection (fun j => !(s j)) A = projection (fun j => !(s j)) B

inductive Route {A : Type} (e : A → A → Prop) : ℕ → A → A → Prop
  | nil (x : A) : Route e 0 x x
  | cons {x y z : A} {n : ℕ} : e x y → Route e n y z → Route e (n+1) x z

inductive PAM where
  | ala
  | trp
  deriving DecidableEq, BEq

def firstWord (n : ℕ) : List PAM := List.replicate n .trp ++ List.replicate (2*n) .ala
def otherWord (n : ℕ) : List PAM := List.replicate (2*n) .ala ++ List.replicate n .trp

noncomputable def pamCost : PAM → PAM → ℝ
  | .ala, .ala => -2
  | .trp, .trp => -17
  | _, _ => 6

def mergedRows {L : Type} : List Step → List L → List L → List (Option L × Option L)
  | [], _, _ => []
  | s :: ss, a, b =>
    let u := if takeFirst s then a.head? else none
    let v := if takeSecond s then b.head? else none
    (u,v) :: mergedRows ss (if takeFirst s then a.drop 1 else a)
      (if takeSecond s then b.drop 1 else b)

def matchesWW (n : ℕ) (s : List Step) : ℕ :=
  ((mergedRows s (firstWord n) (otherWord n)).filter (· == (some .trp, some .trp))).length

noncomputable def pamEnergy (n : ℕ) (δ : ℝ) (s : List Step) : ℝ :=
  let rows := mergedRows s (firstWord n) (otherWord n)
  pairScore pamCost 3 δ (rows.map Prod.fst) (rows.map Prod.snd)

def pathsUpTo : ℕ → Finset (List Step)
  | 0 => {[]}
  | n+1 => insert [] ((Finset.univ.product (pathsUpTo n)).image (fun v => v.1 :: v.2))

def paths (n : ℕ) : Finset (List Step) :=
  (pathsUpTo (6*n)).filter (fun p => takes p takeFirst = 3*n ∧ takes p takeSecond = 3*n)

def best (n : ℕ) : List Step :=
  List.replicate (2*n) .second ++ List.replicate n .both ++ List.replicate (2*n) .first

noncomputable def boltzmann (n : ℕ) (δ τ : ℝ) (p : List Step) : ℝ :=
  Real.exp (-(τ * pamEnergy n δ p))


open scoped BigOperators

theorem singleton_run_count (x : List Kind) : charges .none x = isolated x := by
  sorry

theorem pattern_multiplicity {a b g h : ℕ} (left : Fin a → Fin g) (right : Fin b → Fin h)
    (U : Fin g → ℕ → Bool) (V : Fin h → ℕ → Bool) (steps : List Step) :
    (∑ i : Fin a, ∑ j : Fin b, isolated (pairTrace (U (left i)) (V (right j)) steps 0 0)) =
      ∑ u : Fin g, ∑ v : Fin h, classSize left u * classSize right v *
        charges .none (pairTrace (U u) (V v) steps 0 0) := by
  sorry

theorem singleton_history (mask : ℕ → Bool) (steps : List Step) :
    reconstructed mask (history steps).1 (history steps).2 =
      lastRun .none (pairTrace (fun _ => true) mask steps 0 0) := by
  sorry

theorem partition_recurrence {A B : Type} (initial : Finset A) (continuations : A → Finset B)
    (η : ℝ) (edge : A → ℝ) (rest : A → B → ℝ) :
    (∑ a ∈ initial, ∑ b ∈ continuations a, Real.exp (-(η*(edge a + rest a b)))) =
      ∑ a ∈ initial, Real.exp (-(η*edge a)) *
        (∑ b ∈ continuations a, Real.exp (-(η*rest a b))) := by
  sorry

theorem marked_balance {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z = flow β η e₂ e₁ p₂ p₁ z := by
  sorry

theorem duplicate_transfer_direction (q t : ℕ) (u v e : ℝ)
    (interior₁ : 0 < t) (interior₂ : t < q) (nonneg : 0 ≤ e) :
    (∀ k, t ≤ k → k < q →
        transferEnergy q u v e (k+1) ≤ transferEnergy q u v e k) ∨
    (∀ k, 0 < k → k ≤ t →
        transferEnergy q u v e (k-1) ≤ transferEnergy q u v e k) := by
  sorry

theorem duplicates_no_barrier {L : Type} {D : ℕ} (words : Fin D → List L)
    (x y : List L) (onlyTwo : ∀ i, words i = x ∨ words i = y)
    (subst : L → L → ℝ) (symm : ∀ a b, subst a b = subst b a)
    (gap δ : ℝ) (ownX : selfOptimal subst gap δ x) (ownY : selfOptimal subst gap δ y)
    (A : Alignment L D) (legal : valid words A) :
    let E := score subst gap δ
    ∃ B : Alignment L D, valid words B ∧
      (∀ C, valid words C → E B ≤ E C) ∧
      ∃ k ≤ D*(D-1)+1, Route
        (fun C C' => valid words C ∧ valid words C' ∧ allows words x C C' ∧ E C' ≤ E C)
        k A B := by
  sorry

theorem near_optimal_count {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    ((paths n).filter (fun p => matchesWW n p = n-r)).card ≤ (2*n*(6*n+1))^(2*r) := by
  sorry

theorem cold_jump {n : ℕ} (hn : 0 < n) {δ τ : ℝ} (nonneg : 0 ≤ δ) (cool : 0 ≤ τ) :
    let z := ∑ p ∈ paths n, boltzmann n δ τ p
    let q := (1 + Real.sqrt 2)^(6*n) * Real.exp (-(7*τ*n))
    let t := (2*(n : ℝ)*(6*n+1))^2 * Real.exp (-(23*τ))
    (∑ p ∈ (paths n).filter (fun p => 0 < matchesWW n p), boltzmann n δ τ p) / z
      ≥ 1 - min 1 q ∧
    (t < 1 → boltzmann n δ τ (best n) / z ≥ 1 / (1 + t/(1-t) + q)) := by
  sorry

end ProfileAnnealingChallenge
