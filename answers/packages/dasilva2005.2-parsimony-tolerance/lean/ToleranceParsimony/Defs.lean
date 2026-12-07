module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace ToleranceParsimony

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

noncomputable def Initial {α : Type*} [Fintype α] [DecidableEq α] : Forest α :=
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

/-- Compatibility means at least one of the four intersections of
the two bipartitions is empty. -/
def compatibleSides {α : Type*} [Fintype α] [DecidableEq α] (a b : Finset α) : Prop :=
  Disjoint a b ∨ Disjoint a bᶜ ∨ Disjoint aᶜ b ∨ Disjoint aᶜ bᶜ

/-- Enumerate joins in a fixed order of arms. The index range lists
each unordered pair once. -/
def exampleChildren (f : Forest (Fin 5)) : List (Forest (Fin 5)) :=
  (List.range f.length).flatMap fun i =>
    (List.range f.length).filterMap fun j =>
      if i < j then
        match f[i]?, f[j]? with
        | some a, some b => some (Arm.join a b :: (f.eraseIdx j).eraseIdx i)
        | _, _ => none
      else none

def exampleStart : Forest (Fin 5) := [Arm.leaf 0, Arm.leaf 1, Arm.leaf 2, Arm.leaf 3, Arm.leaf 4]

def examplePaths : List (Forest (Fin 5) × Forest (Fin 5)) :=
  (exampleChildren exampleStart).flatMap fun f => (exampleChildren f).map fun g => (f, g)

def exampleRegret (relative : Bool) (f g : Forest (Fin 5)) : ℚ :=
  let best := ((exampleChildren f).map (Score FiveSites)).foldl min (Score FiveSites f)
  let gap := Score FiveSites g - best
  if relative then gap / best else gap

def examplePathTolerance (relative : Bool) (path : Forest (Fin 5) × Forest (Fin 5)) : ℚ :=
  max (exampleRegret relative exampleStart path.1) (exampleRegret relative path.1 path.2)

def exampleOptimumTolerances (relative : Bool) : List ℚ :=
  ((examplePaths.filter fun path => Score FiveSites path.2 == 10).map
    (examplePathTolerance relative))

end ToleranceParsimony
