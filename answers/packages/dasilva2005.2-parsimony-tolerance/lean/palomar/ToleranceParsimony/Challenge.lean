import Mathlib

set_option autoImplicit false

namespace ToleranceParsimonyChallenge

open scoped BigOperators

inductive Arm (α : Type*) where
  | leaf : α → Arm α
  | join : Arm α → Arm α → Arm α

abbrev Forest (α : Type*) := List (Arm α)

def Arm.leaves {α : Type*} [DecidableEq α] : Arm α → Finset α
  | .leaf a => {a}
  | .join a b => a.leaves ∪ b.leaves

def Arm.wellFormed {α : Type*} [DecidableEq α] : Arm α → Prop
  | .leaf _ => True
  | .join a b => Disjoint a.leaves b.leaves ∧ a.wellFormed ∧ b.wellFormed

def Arm.clades {α : Type*} [DecidableEq α] : Arm α → List (Finset α)
  | .leaf a => [{a}]
  | .join a b => (a.leaves ∪ b.leaves) :: (a.clades ++ b.clades)

def Valid {α : Type*} [Fintype α] [DecidableEq α] (F : Forest α) : Prop :=
  (∀ a ∈ F, a.wellFormed) ∧ F.Pairwise (fun a b => Disjoint a.leaves b.leaves) ∧
    F.foldl (fun U a => U ∪ a.leaves) ∅ = Finset.univ

structure Site (α σ : Type*) where
  obs : α → Finset σ
  weight : ℚ

structure RootMask (σ : Type*) where
  inside : ℕ
  mask : Finset σ

def fitch {α σ : Type*} [DecidableEq σ] (obs : α → Finset σ) : Arm α → RootMask σ
  | .leaf a => ⟨0, obs a⟩
  | .join a b =>
    let p := fitch obs a
    let q := fitch obs b
    let both := p.mask ∩ q.mask
    if both.Nonempty then ⟨p.inside + q.inside, both⟩
    else ⟨p.inside + q.inside + 1, p.mask ∪ q.mask⟩

def frequency {σ : Type*} [DecidableEq σ] (arms : List (RootMask σ)) (x : σ) : ℕ :=
  (arms.filter fun a => decide (x ∈ a.mask)).length

def peak {σ : Type*} [Fintype σ] [DecidableEq σ] (arms : List (RootMask σ)) : ℕ :=
  Finset.univ.sup (frequency arms)

def modes {σ : Type*} [Fintype σ] [DecidableEq σ] (arms : List (RootMask σ)) : Finset σ :=
  Finset.univ.filter (fun x => frequency arms x = peak arms)

def star {σ : Type*} [Fintype σ] [DecidableEq σ] (arms : List (RootMask σ)) : ℕ :=
  (arms.map RootMask.inside).sum + (arms.length - peak arms)

def Joined {σ : Type*} [DecidableEq σ] (p q : RootMask σ) : RootMask σ :=
  let both := p.mask ∩ q.mask
  if both.Nonempty then ⟨p.inside + q.inside, both⟩
  else ⟨p.inside + q.inside + 1, p.mask ∪ q.mask⟩

def ModalGain {σ : Type*} [Fintype σ] [DecidableEq σ] (rest : List (RootMask σ))
    (p q : RootMask σ) : ℕ :=
  if (p.mask ∩ q.mask).Nonempty ∧
      (modes (p :: q :: rest) \ (p.mask ∪ q.mask)).Nonempty then 1 else 0

def Score {α σ : Type*} [Fintype σ] [DecidableEq σ] (sites : List (Site α σ))
    (F : Forest α) : ℚ :=
  (sites.map (fun s => s.weight * (star (F.map (fitch s.obs)) : ℚ))).sum

def Join {α : Type*} (F G : Forest α) : Prop :=
  3 < F.length ∧ ∃ i j : ℕ, i < j ∧ j < F.length ∧
    ∃ a b : Arm α, F[i]? = some a ∧ F[j]? = some b ∧
      ((G.Perm ((.join a b) :: (F.eraseIdx j).eraseIdx i)) ∨
       (G.Perm ((.join b a) :: (F.eraseIdx j).eraseIdx i)))

def BestChild {α σ : Type*} [Fintype σ] [DecidableEq σ] (sites : List (Site α σ))
    (F : Forest α) (cost : ℚ) : Prop :=
  (∃ G, Join F G ∧ Score sites G = cost) ∧ (∀ G, Join F G → cost ≤ Score sites G)

noncomputable def Regret (relative : Bool) (best current : ℚ) : WithTop ℚ :=
  if relative then
    if 0 < best then ((current - best) / best : ℚ)
    else if best = current then 0 else ⊤
  else (current - best : ℚ)

def Allowed {α σ : Type*} [Fintype σ] [DecidableEq σ] (sites : List (Site α σ))
    (relative : Bool) (epsilon : ℚ) (F G : Forest α) : Prop :=
  Join F G ∧ ∃ b, BestChild sites F b ∧ Regret relative b (Score sites G) ≤ (epsilon : WithTop ℚ)

def Reaches {V : Type*} (allowed : V → V → Prop) (start last : V) : Prop :=
  Relation.ReflTransGen allowed start last

def Need {V : Type*} (edge : V → V → Prop) (weight : V → V → WithTop ℚ)
    (start : V) (beta : V → WithTop ℚ) : Prop :=
  beta start = 0 ∧ ∀ v, v ≠ start →
    IsLeast ({x | x = ⊤ ∨ ∃ u, edge u v ∧ x = max (beta u) (weight u v)}) (beta v)

def Initial {α : Type*} [Fintype α] [DecidableEq α] : Forest α :=
  ((Finset.univ : Finset α).toList).map Arm.leaf

def Displays {α : Type*} [Fintype α] [DecidableEq α] (F : Forest α) (U : Finset α) : Prop :=
  ∃ arm ∈ F, U ∈ arm.clades ∨ (Finset.univ \ U) ∈ arm.clades

def Observed {α σ : Type*} [Fintype α] [DecidableEq α] [DecidableEq σ]
    (site : Site α σ) (U : Finset α) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ ∃ s, U = Finset.univ.filter (fun a => s ∈ site.obs a)

def Binary {α σ : Type*} [DecidableEq σ] (site : Site α σ) : Prop :=
  (∀ a, (site.obs a).card = 1) ∧ ∃ alphabet : Finset σ,
    alphabet.card ≤ 2 ∧ ∀ a, site.obs a ⊆ alphabet

def Perfect {α σ : Type*} [Fintype α] [DecidableEq α] [DecidableEq σ]
    (sites : List (Site α σ)) (T : Forest α) : Prop :=
  ∀ s ∈ sites, 0 < s.weight → ∀ U, Observed s U → Displays T U

def SplitEq {α : Type*} [Fintype α] [DecidableEq α] (T U : Forest α) : Prop :=
  ∀ A, Displays T A ↔ Displays U A

noncomputable def Hierarchy {α σ : Type*} [Fintype α] [DecidableEq α] [DecidableEq σ]
    (sites : List (Site α σ)) (root : α) : Finset (Finset α) := by
  classical
  exact Finset.univ.powerset.filter fun A => root ∉ A ∧
    (A.card = 1 ∨ A = Finset.univ.erase root ∨ ∃ s ∈ sites, 0 < s.weight ∧ Observed s A)

noncomputable def Children {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (A : Finset α) : ℕ := by
  classical
  exact (H.filter fun B => B ⊂ A ∧ ¬∃ C ∈ H, B ⊂ C ∧ C ⊂ A).card

noncomputable def SplitKey {α : Type*} [Fintype α] [DecidableEq α]
    (T : Forest α) : Finset (Finset α) := by
  classical
  exact Finset.univ.powerset.filter (Displays T)

def FiveSites : List (Site (Fin 5) Bool) :=
  let ch := fun (x y : Fin 5) (w : ℚ) =>
    ({ obs := fun a => {decide (a = x ∨ a = y)}, weight := w } : Site (Fin 5) Bool)
  [ch 0 1 2, ch 1 2 3, ch 2 3 2]


open scoped BigOperators

theorem attachment_cost {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℕ) (b : ℕ) (S : Finset σ)
    (nonempty : S.Nonempty) (mins : ∀ x, x ∈ S ↔ f x = b)
    (bound : ∀ x, b ≤ f x) (centre : σ) :
    IsLeast (Set.range fun x => f x + if x = centre then 0 else 1)
      (b + if centre ∈ S then 0 else 1) := by
  sorry

theorem modal_join_gain {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p q : RootMask σ) (rest : List (RootMask σ))
    (h : ∀ a ∈ p :: q :: rest, a.mask.Nonempty) :
    star (p :: q :: rest) = star (Joined p q :: rest) + ModalGain rest p q := by
  sorry

theorem minimax_reaches {V : Type*} (edge : V → V → Prop) (level : V → ℕ)
    (weight : V → V → WithTop ℚ) (start : V) (beta : V → WithTop ℚ)
    (acyclic : ∀ u v, edge u v → level u < level v)
    (h : Need edge weight start beta) (eps : ℚ) (pos : 0 ≤ eps) (v : V) :
    Reaches (fun x y => edge x y ∧ weight x y ≤ (eps : WithTop ℚ)) start v ↔
      beta v ≤ (eps : WithTop ℚ) := by
  sorry

theorem zero_threshold_perfect {α σ : Type*} [Fintype α] [DecidableEq α]
    [Fintype σ] [DecidableEq σ] (ns : 3 ≤ Fintype.card α)
    (sites : List (Site α σ))
    (data : ∀ s ∈ sites, 0 ≤ s.weight ∧ Binary s)
    (compatible : ∃ U : Forest α, Valid U ∧ U.length = 3 ∧ Perfect sites U)
    (T : Forest α) (hT : Valid T) (arity : T.length = 3) :
    Perfect sites T ↔ ∃ G : Forest α, Valid G ∧ G.length = 3 ∧ SplitEq T G ∧
      Reaches (Allowed sites false 0) Initial G := by
  sorry

theorem refinement_count {α σ : Type*} [Fintype α] [DecidableEq α]
    [Fintype σ] [DecidableEq σ] (ns : 3 ≤ Fintype.card α)
    (sites : List (Site α σ)) (data : ∀ s ∈ sites, 0 ≤ s.weight ∧ Binary s)
    (compatible : ∃ U : Forest α, Valid U ∧ U.length = 3 ∧ Perfect sites U)
    (root : α) :
    let H := Hierarchy sites root
    let keys : Set (Finset (Finset α)) :=
      {K | ∃ T : Forest α, Valid T ∧ T.length = 3 ∧ Perfect sites T ∧ K = SplitKey T}
    keys.ncard = ∏ A ∈ H, ∏ i ∈ Finset.range (Children H A - 1), (2 * i + 1) := by
  sorry

theorem witness_absolute (epsilon : ℚ) (nonnegative : 0 ≤ epsilon) :
    (∃ G : Forest (Fin 5), Valid G ∧ G.length = 3 ∧ Score FiveSites G = 10 ∧
      Reaches (Allowed FiveSites false epsilon) Initial G) ↔ 1 ≤ epsilon := by
  sorry

theorem witness_relative (epsilon : ℚ) (nonnegative : 0 ≤ epsilon) :
    (∃ G : Forest (Fin 5), Valid G ∧ G.length = 3 ∧ Score FiveSites G = 10 ∧
      Reaches (Allowed FiveSites true epsilon) Initial G) ↔ (1 / 11 : ℚ) ≤ epsilon := by
  sorry

end ToleranceParsimonyChallenge
