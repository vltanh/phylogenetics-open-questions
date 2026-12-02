import Mathlib

namespace LocalPairMatrices

inductive Move where
  | C | D | R
  deriving DecidableEq

structure Shape where
  n : ℕ
  m : ℕ
  cap : ℕ

structure Node where
  i : ℕ
  j : ℕ
  k : ℕ
  last : Move
  deriving DecidableEq

def start : Node := ⟨0, 0, 0, .D⟩

def predecessors (v : Node) : List Node :=
  match v.last with
  | .C =>
    if v.i = 0 ∨ v.j = 0 then [] else
      [⟨v.i - 1, v.j - 1, v.k, .C⟩] ++
        (if v.k = 0 then [] else [Move.D, .R].map (fun op => ⟨v.i - 1, v.j - 1, v.k - 1, op⟩))
  | .D =>
    if v.i = 0 then [] else [Move.C, .D].map (fun op => ⟨v.i - 1, v.j, v.k, op⟩)
  | .R =>
    if v.j = 0 then [] else [Move.C, .D, .R].map (fun op => ⟨v.i, v.j - 1, v.k, op⟩)

def successors (s : Shape) (v : Node) : List Node :=
  let nextK := if v.last = .C then v.k else v.k + 1
  (if v.i < s.n ∧ v.last ≠ .R then [⟨v.i + 1, v.j, v.k, .D⟩] else []) ++
  (if v.j < s.m then [⟨v.i, v.j + 1, v.k, .R⟩] else []) ++
  (if v.i < s.n ∧ v.j < s.m ∧ nextK ≤ s.cap then [⟨v.i + 1, v.j + 1, nextK, .C⟩] else [])

abbrev Label (R : ℕ) := Option (Fin R)

def labels (R : ℕ) : List (Label R) :=
  none :: (List.finRange R).map some

structure Parameters (R : ℕ) where
  odds : ℕ → ℕ → Fin R → ℚ
  transition : ℕ → ℕ → Label R → Fin R → ℚ

def edgeValue {R : ℕ} (p : Parameters R) (v : Node) (old new : Label R) : ℚ :=
  if v.last = .C then
    new.elim 0 (fun r => p.transition v.i v.j old r * p.odds v.i v.j r)
  else if old = new then 1 else 0

/-- Forward sum on the canonical graph. Fuel is the sum of coordinates plus one. -/
def forwardRaw {R : ℕ} (p : Parameters R) : ℕ → Node → Label R → ℚ
  | 0, _, _ => 0
  | fuel + 1, v, r =>
    if v = start then (if r = none then 1 else 0) else
      ((predecessors v).map (fun u =>
        ((labels R).map (fun old => forwardRaw p fuel u old * edgeValue p v old r)).sum)).sum

def forward {R : ℕ} (p : Parameters R) (v : Node) (r : Label R) : ℚ :=
  forwardRaw p (v.i + v.j + 1) v r

/-- Backward sum with a terminal factor depending on the number of blocks. -/
def backwardRaw {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) :
    ℕ → Node → Label R → ℚ
  | 0, _, _ => 0
  | fuel + 1, v, r =>
    if v.i = s.n ∧ v.j = s.m then β v.k else
      ((successors s v).map (fun u =>
        ((labels R).map (fun new => edgeValue p u r new * backwardRaw s p β fuel u new)).sum)).sum

def backward {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ)
    (v : Node) (r : Label R) : ℚ :=
  backwardRaw s p β (s.n - v.i + (s.m - v.j) + 1) v r

def terminalForward {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) : ℚ :=
  ∑ k : Fin (s.cap + 1), β k.val * (
    ([Move.C, .D, .R].map (fun op =>
      ((labels R).map (forward p ⟨s.n, s.m, k.val, op⟩)).sum)).sum)

def countParameters : Parameters 1 where
  odds := fun _ _ _ => 1
  transition := fun _ _ _ _ => 1

def blockCount (s : Shape) (k : ℕ) : ℚ :=
  terminalForward s countParameters (fun j => if j = k then 1 else 0)

def terminalPrior (s : Shape) (prior : ℕ → ℚ) (k : ℕ) : ℚ :=
  prior k / blockCount s k

abbrev Path (R : ℕ) := List (Node × Label R)

def enumerate {R : ℕ} (s : Shape) (p : Parameters R) :
    ℕ → Node → Label R → List (Path R × ℚ)
  | 0, _, _ => []
  | fuel + 1, v, r =>
    if v.i = s.n ∧ v.j = s.m then [([(v,r)], 1)] else
      (successors s v).flatMap (fun u =>
        (labels R).flatMap (fun new =>
          (enumerate s p fuel u new).map (fun (tail, mass) =>
            ((v,r) :: tail, edgeValue p u r new * mass))))

def fullPaths {R : ℕ} (s : Shape) (p : Parameters R) : List (Path R × ℚ) :=
  enumerate s p (s.n + s.m + 1) start none

def matchedPairs {R : ℕ} (path : Path R) : List (ℕ × ℕ) :=
  path.filterMap (fun (v, _) => if v.last = .C then some (v.i, v.j) else none)

def matchingBlocks (matching : List (ℕ × ℕ)) : ℕ :=
  if matching.isEmpty then 0 else 1 +
    ((matching.zip (matching.drop 1)).filter (fun (a,b) =>
      decide (b.1 ≠ a.1 + 1 ∨ b.2 ≠ a.2 + 1))).length

def validMatching (s : Shape) (matching : List (ℕ × ℕ)) : Prop :=
  matching.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) ∧
    (∀ cell ∈ matching, 0 < cell.1 ∧ cell.1 ≤ s.n ∧ 0 < cell.2 ∧ cell.2 ≤ s.m) ∧
    matchingBlocks matching ≤ s.cap

def terminalFactor {R : ℕ} (β : ℕ → ℚ) (path : Path R) : ℚ :=
  (path.getLast?).elim 0 (fun loc => β loc.1.k)

def enumeratedTotal {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) : ℚ :=
  ((fullPaths s p).map (fun (path, mass) => mass * terminalFactor β path)).sum

def matchMass {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ)
    (i j : ℕ) (r : Fin R) : ℚ :=
  ∑ k : Fin (s.cap + 1), let v : Node := ⟨i, j, k.val, .C⟩
    forward p v (some r) * backward s p β v (some r)

def pathMatch {R : ℕ} (path : Path R) (i j : ℕ) (r : Fin R) : Bool :=
  path.any (fun (v, label) =>
    decide (v.i = i ∧ v.j = j ∧ v.last = .C ∧ label = some r))

def enumeratedMatch {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ)
    (i j : ℕ) (r : Fin R) : ℚ :=
  ((fullPaths s p).map (fun (path, mass) =>
    if pathMatch path i j r then mass * terminalFactor β path else 0)).sum

def independent {R : ℕ} (odds λ : ℕ → ℕ → Fin R → ℚ) : Parameters R where
  odds := odds
  transition := fun i j _ => λ i j

def mixtureOdds {R : ℕ} (odds λ : ℕ → ℕ → Fin R → ℚ) (i j : ℕ) : ℚ :=
  ∑ r, λ i j r * odds i j r

def collapsed {R : ℕ} (odds λ : ℕ → ℕ → Fin R → ℚ) : Parameters 1 where
  odds := fun i j _ => mixtureOdds odds λ i j
  transition := fun _ _ _ _ => 1

def likelihood {α : Type} {n m : ℕ} (p q : α → ℚ)
    (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m)) (x : Fin n → α) (y : Fin m → α) : ℚ :=
  (∏ i, if i ∈ matching.map Prod.fst then 1 else p (x i)) *
    (∏ j, if j ∈ matching.map Prod.snd then 1 else q (y j)) *
    (matching.map (fun (i,j) => emission i j (x i) (y j))).prod

def background {α : Type} {n m : ℕ} (p q : α → ℚ) (x : Fin n → α) (y : Fin m → α) : ℚ :=
  (∏ i, p (x i)) * (∏ j, q (y j))

def equalInput {α : Type} [DecidableEq α] (p : α → ℚ) (η : ℚ) (a b : α) : ℚ :=
  (1 - η) * p a * p b + η * p a * (if a = b then 1 else 0)

end LocalPairMatrices

namespace LocalPairMatricesChallenge

open LocalPairMatrices

theorem likelihood_normalized {α : Type} [Fintype α] {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m))
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : (∑ a, p a) = 1) (hq : (∑ b, q b) = 1)
    (hPair : ∀ i j, (∑ a, ∑ b, emission i j a b) = 1) :
    ∑ x : Fin n → α, ∑ y : Fin m → α, likelihood p q emission matching x y = 1 := by
  sorry

theorem likelihood_eq_background_mul_odds {α : Type} {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m)) (x : Fin n → α) (y : Fin m → α)
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b) :
    likelihood p q emission matching x y =
      background p q x y *
        (matching.map (fun (i,j) => emission i j (x i) (y j) / (p (x i) * q (y j)))).prod := by
  sorry

theorem canonical_path_bijection (s : Shape) (matching : List (ℕ × ℕ))
    (hMatching : validMatching s matching) :
    ∃! path : Path 1,
      (path, 1) ∈ fullPaths s countParameters ∧ matchedPairs path = matching ∧
      (path.getLast?).any (fun final => decide (final.1.k = matchingBlocks matching)) = true := by
  sorry

theorem block_prior_is_normalized (s : Shape) (prior : ℕ → ℚ)
    (hSupport : ∀ k : Fin (s.cap + 1), blockCount s k.val = 0 → prior k.val = 0)
    (hTotal : (∑ k : Fin (s.cap + 1), prior k.val) = 1) :
    terminalForward s countParameters (terminalPrior s prior) = 1 := by
  sorry

theorem forward_backward_total {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) :
    terminalForward s p β = enumeratedTotal s p β ∧
      backward s p β start none = enumeratedTotal s p β := by
  sorry

theorem through_match_exact {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ)
    (i j : ℕ) (hi : 0 < i ∧ i ≤ s.n) (hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    matchMass s p β i j r = enumeratedMatch s p β i j r := by
  sorry

theorem independent_total_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds λ : ℕ → ℕ → Fin R → ℚ) :
    terminalForward s (independent odds λ) β = terminalForward s (collapsed odds λ) β := by
  sorry

theorem local_label_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds λ : ℕ → ℕ → Fin R → ℚ)
    (i j : ℕ) (hi : 0 < i ∧ i ≤ s.n) (hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    mixtureOdds odds λ i j * matchMass s (independent odds λ) β i j r =
      λ i j r * odds i j r * matchMass s (collapsed odds λ) β i j 0 := by
  sorry

theorem equal_input_identity {α : Type} [Fintype α] [DecidableEq α]
    (p : α → ℚ) (η : ℚ) (hp : (∑ a, p a) = 1) :
    ∑ a, equalInput p η a a = η + (1 - η) * ∑ a, (p a)^2 := by
  sorry

end LocalPairMatricesChallenge
