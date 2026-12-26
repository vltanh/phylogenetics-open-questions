import Mathlib

namespace ZoneTailsChallenge

open scoped BigOperators

inductive Kind where
  | im | mm | me | ie
  deriving DecidableEq

abbrev Table := Kind → ℕ → ℕ → ℝ

structure Envelope where
  scale : Kind → ℝ
  first : Kind → ℝ
  second : Kind → ℝ

def productWeight (e : Envelope) (t : Kind) (a b : ℕ) : ℝ :=
  e.scale t * (e.first t) ^ a * (e.second t) ^ b

def Envelope.Valid (e : Envelope) (c : ℕ) (K : Table) : Prop :=
  (∀ t, 0 ≤ e.scale t ∧ 0 < e.first t ∧ e.first t ≤ 1 ∧
     0 < e.second t ∧ e.second t ≤ 1) ∧
  ∀ t a b, c < a ∨ c < b → K t a b ≤ productWeight e t a b

noncomputable def lower (c : ℕ) (K : Table) : Table := fun t a b =>
  if a ≤ c ∧ b ≤ c then K t a b else 0

noncomputable def upper (c : ℕ) (K : Table) (e : Envelope) : Table := fun t a b =>
  if a ≤ c ∧ b ≤ c then K t a b else productWeight e t a b

inductive State where
  | entry | exit
  | down (i : ℕ) | up (i : ℕ)
  | longA (i : ℕ) | loopAB
  | shortA (i : ℕ) | longB (i : ℕ)
  deriving DecidableEq

structure Arc where
  src : State
  dst : State
  first : ℕ
  second : ℕ
  weight : ℝ

-- The compulsory match, if there is one, is added when exiting the gap module.
noncomputable def squareArcs (c : ℕ) (K : Table) (t : Kind) : List Arc :=
  [⟨.entry, .down 0, 0, 0, 1⟩, ⟨.up 0, .exit, 0, 0, 1⟩] ++
  (List.range c).map (fun a => ⟨.down a, .down (a + 1), 1, 0, 1⟩) ++
  (List.range c).map (fun b => ⟨.up (b + 1), .up b, 0, 1, 1⟩) ++
  (List.range (c + 1)).flatMap (fun a =>
    (List.range (c + 1)).map (fun b => ⟨.down a, .up b, 0, 0, K t a b⟩))

noncomputable def tailArcs (c : ℕ) (e : Envelope) (t : Kind) : List Arc :=
  let r := e.first t
  let s := e.second t
  let M := e.scale t
  [⟨.entry, .longA 0, 0, 0, M⟩,
   ⟨.longA (c + 1), .longA (c + 1), 1, 0, r⟩,
   ⟨.longA (c + 1), .loopAB, 0, 0, 1⟩,
   ⟨.loopAB, .loopAB, 0, 1, s⟩, ⟨.loopAB, .exit, 0, 0, 1⟩,
   ⟨.entry, .shortA 0, 0, 0, M⟩,
   ⟨.longB (c + 1), .longB (c + 1), 0, 1, s⟩,
   ⟨.longB (c + 1), .exit, 0, 0, 1⟩] ++
  (List.range (c + 1)).map (fun a => ⟨.longA a, .longA (a + 1), 1, 0, r⟩) ++
  (List.range c).map (fun a => ⟨.shortA a, .shortA (a + 1), 1, 0, r⟩) ++
  (List.range (c + 1)).map (fun a => ⟨.shortA a, .longB 0, 0, 0, 1⟩) ++
  (List.range (c + 1)).map (fun b => ⟨.longB b, .longB (b + 1), 0, 1, s⟩)

noncomputable def paths (arcs : List Arc) : ℕ → State → ℕ → ℕ → List ℝ
  | 0, q, a, b => if q = .exit ∧ a = 0 ∧ b = 0 then [1] else []
  | fuel + 1, q, a, b =>
    if q = .exit then
      if a = 0 ∧ b = 0 then [1] else []
    else arcs.flatMap fun edge =>
      if edge.src = q ∧ edge.first ≤ a ∧ edge.second ≤ b then
        (paths arcs fuel edge.dst (a - edge.first) (b - edge.second)).map
          (fun w => edge.weight * w)
      else []

noncomputable def modulePaths (arcs : List Arc) (a b : ℕ) : List ℝ :=
  paths arcs (a + b + 4) .entry a b

def stateCount (arcs : List Arc) : ℕ :=
  (arcs.flatMap fun edge => [edge.src, edge.dst]).toFinset.card

noncomputable def compiledTable (c : ℕ) (K : Table) (e : Option Envelope) : Table :=
  fun t a b =>
    ((modulePaths
      (squareArcs c K t ++ (match e with | none => [] | some env => tailArcs c env t))
      a b)).sum

structure Zone where
  kind : Kind
  first : ℕ
  second : ℕ

def MatchList.Valid (m n i j : ℕ) : List (ℕ × ℕ) → Prop
  | [] => i ≤ m ∧ j ≤ n
  | (p, q) :: rest => i < p ∧ j < q ∧ MatchList.Valid m n p q rest

structure Skeleton (m n : ℕ) where
  «matches» : List (ℕ × ℕ)
  valid : MatchList.Valid m n 0 0 «matches»

def zonesFrom (m n i j : ℕ) (start : Bool) : List (ℕ × ℕ) → List Zone
  | [] => [⟨if start then .ie else .me, m - i, n - j⟩]
  | (p, q) :: rest =>
    ⟨if start then .im else .mm, p - i - 1, q - j - 1⟩ ::
      zonesFrom m n p q false rest

def Skeleton.zones {m n : ℕ} (o : Skeleton m n) : List Zone :=
  zonesFrom m n 0 0 true o.«matches»

def inCap {m n : ℕ} (c : ℕ) (o : Skeleton m n) : Prop :=
  ∀ z ∈ o.zones, z.first ≤ c ∧ z.second ≤ c

noncomputable def weight {m n : ℕ} (K : Table) (Q : Skeleton m n → ℝ)
    (o : Skeleton m n) : ℝ :=
  Q o * (o.zones.map (fun z => K z.kind z.first z.second)).prod

noncomputable def likelihood {m n : ℕ} (Ω : Finset (Skeleton m n)) (K : Table)
    (Q : Skeleton m n → ℝ) : ℝ :=
  ∑ o ∈ Ω, weight K Q o

noncomputable def posterior {m n : ℕ} (Ω : Finset (Skeleton m n)) (K : Table)
    (Q : Skeleton m n → ℝ) (o : Skeleton m n) : ℝ :=
  weight K Q o / likelihood Ω K Q

noncomputable def restrictedPosterior {m n : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (Q : Skeleton m n → ℝ) (c : ℕ) (o : Skeleton m n) : ℝ := by
  classical
  exact (if inCap c o then posterior Ω K Q o else 0) /
    (∑ p ∈ Ω, if inCap c p then posterior Ω K Q p else 0)

noncomputable def totalVariation {m n : ℕ} (Ω : Finset (Skeleton m n))
    (p q : Skeleton m n → ℝ) : ℝ :=
  (∑ o ∈ Ω, |p o - q o|) / 2

end ZoneTailsChallenge

namespace ZoneTailsChallenge

open scoped BigOperators

theorem square_module (c a b : ℕ) (K : Table) (t : Kind) :
    modulePaths (squareArcs c K t) a b =
      if a ≤ c ∧ b ≤ c then [K t a b] else [] := by
  sorry

theorem upper_module (c a b : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    modulePaths (squareArcs c K t ++ tailArcs c e t) a b = [upper c K e t a b] := by
  sorry

theorem arc_count (c : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    (squareArcs c K t ++ tailArcs c e t).length ≤ 20 * (c + 1) ^ 2 := by
  sorry

theorem state_count (c : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    stateCount (squareArcs c K t ++ tailArcs c e t) ≤ 10 * (c + 1) := by
  sorry

theorem compiled_likelihoods {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ) :
    likelihood Ω (compiledTable c K none) Q = likelihood Ω (lower c K) Q ∧
    likelihood Ω (compiledTable c K (some e)) Q = likelihood Ω (upper c K e) Q := by
  sorry

theorem likelihood_bracket {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ o, 0 ≤ Q o) (he : e.Valid c K) :
    likelihood Ω (lower c K) Q ≤ likelihood Ω K Q ∧
      likelihood Ω K Q ≤ likelihood Ω (upper c K e) Q := by
  sorry

theorem lower_is_conditioning {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (Q : Skeleton m n → ℝ) (o : Skeleton m n)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ p, 0 ≤ Q p)
    (hpos : 0 < likelihood Ω (lower c K) Q) :
    posterior Ω (lower c K) Q o = restrictedPosterior Ω K Q c o := by
  sorry

theorem posterior_certificate {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ o, 0 ≤ Q o) (he : e.Valid c K)
    (hpos : 0 < likelihood Ω (lower c K) Q) :
    totalVariation Ω (posterior Ω K Q) (posterior Ω (lower c K) Q) =
      1 - likelihood Ω (lower c K) Q / likelihood Ω K Q ∧
    totalVariation Ω (posterior Ω K Q) (posterior Ω (lower c K) Q) ≤
      1 - likelihood Ω (lower c K) Q / likelihood Ω (upper c K e) Q := by
  sorry

theorem cap_exact {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hm : m ≤ c) (hn : n ≤ c) :
    likelihood Ω (lower c K) Q = likelihood Ω K Q ∧
      likelihood Ω K Q = likelihood Ω (upper c K e) Q := by
  sorry

end ZoneTailsChallenge
