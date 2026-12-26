module

public import Mathlib

/-! # The sharp quartet-consensus approximation ratio

Independent challenge: literal binary trees, actual quartet coordinates, and
exact union-of-input-splits eligibility. The copied elementary proofs only
justify dependent indexing. All research theorem proofs below are omitted.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
-- Exact declarations from AstralRatio/Hierarchy.lean
namespace AstralHierarchy

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

end AstralHierarchy

-- Exact declarations from AstralRatio/Hierarchy.lean
namespace AstralHierarchy
variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def clusters : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .fork l r => insert (leaves l ∪ leaves r) (clusters l ∪ clusters r)

def Valid : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ Disjoint (leaves l) (leaves r)

def Separates (A : Finset α) (a b c d : α) : Prop :=
  a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

def Displays (t : Tree α) (a b c d : α) : Prop :=
  ∃ A ∈ clusters t, Separates A a b c d ∨ Separates A c d a b

end AstralHierarchy

-- Exact declarations from AstralRatio/Comb.lean
namespace AstralHierarchy
variable {α : Type*} [DecidableEq α]

def prepend : List α → Tree α → Tree α
  | [], t => t
  | a :: xs, t => .fork (.leaf a) (prepend xs t)

end AstralHierarchy

-- Exact declarations from AstralRatio/Restrict.lean
namespace AstralHierarchy
variable {α : Type*} [DecidableEq α]

def optClusters (t : Option (Tree α)) : Finset (Finset α) :=
  t.elim ∅ clusters

def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

def OptDisplays (t : Option (Tree α)) (a b c d : α) : Prop :=
  ∃ A ∈ optClusters t, Separates A a b c d ∨ Separates A c d a b

def prependOpt : List α → Option (Tree α) → Option (Tree α)
  | [], t => t
  | a :: xs, t => join (some (.leaf a)) (prependOpt xs t)

end AstralHierarchy

-- Exact declarations from AstralRatio/SmallCharts.lean
namespace AstralRatio
open AstralHierarchy

instance separatesDecidable (S : Finset (Fin 4)) (a b c d : Fin 4) :
    Decidable (Separates S a b c d) := by
  unfold Separates
  infer_instance

instance optDisplaysDecidable (t : Option (AstralHierarchy.Tree (Fin 4))) (a b c d : Fin 4) :
    Decidable (OptDisplays t a b c d) := by
  unfold OptDisplays
  infer_instance

def fourLabels : List (Fin 4) := [0, 1, 2, 3]

def aLabels (a : Fin 5) : List (Fin 4) := fourLabels.take a.val

def cLabels (a c : Fin 5) : List (Fin 4) := (fourLabels.drop a.val).take c.val

def dLabels (a c : Fin 5) (outgroup : Bool) : List (Fin 4) :=
  (fourLabels.drop (a.val + c.val)).take
    ((if outgroup then 3 else 4) - (a.val + c.val))

def listTree (xs : List (Fin 4)) : Option (AstralHierarchy.Tree (Fin 4)) := prependOpt xs none

def smallCentral (a c : Fin 5) (outgroup : Bool) : Option (AstralHierarchy.Tree (Fin 4)) :=
  prependOpt (dLabels a c outgroup) (join (listTree (aLabels a)) (listTree (cLabels a c)))

def smallMoved (a c : Fin 5) (outgroup : Bool) (mover : Fin 4) :
    Option (AstralHierarchy.Tree (Fin 4)) :=
  prependOpt (dLabels a c outgroup)
    (join (listTree ((aLabels a).filter (fun x => x ≠ mover)))
      (join (some (.leaf mover)) (listTree (cLabels a c))))

def rawState (t : Option (AstralHierarchy.Tree (Fin 4))) : Fin 4 :=
  if OptDisplays t 0 1 2 3 then 0 else
  if OptDisplays t 0 2 1 3 then 1 else
  if OptDisplays t 0 3 1 2 then 2 else 3

def delta (x y : Fin 4) : ℤ := if x = y then 0 else 1

end AstralRatio

-- Exact declarations from AstralRatio/Counts.lean
namespace AstralRatio

abbrev Pick (n r : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard r)

abbrev CountVector := Fin 5 × Fin 5 × Fin 5 × Fin 5

def countTotal (v : CountVector) : ℕ :=
  v.1.val + v.2.1.val + v.2.2.1.val + v.2.2.2.val

abbrev Distribution := {v : CountVector // countTotal v = 4}

abbrev SupportFiber (k H M : ℕ) (v : Distribution) :=
  Pick k v.1.1.val × Pick H v.1.2.1.val ×
    Pick M v.1.2.2.1.val × Pick M v.1.2.2.2.val

abbrev Support (k H M : ℕ) := Σ v : Distribution, SupportFiber k H M v

end AstralRatio

-- Exact declarations from AstralRatio/Profile.lean
namespace AstralRatio
variable {k H M : ℕ}

def pSet (q : Support k H M) : Finset (Fin k) := q.2.1.1

def bSet (q : Support k H M) : Finset (Fin H) := q.2.2.1.1

def cSet (q : Support k H M) : Finset (Fin M) := q.2.2.2.1.1

def dSet (q : Support k H M) : Finset (Fin M) := q.2.2.2.2.1

@[simp] theorem pSet_card (q : Support k H M) : (pSet q).card = q.1.1.1.val :=
  (Finset.mem_powersetCard.mp q.2.1.2).2

@[simp] theorem bSet_card (q : Support k H M) : (bSet q).card = q.1.1.2.1.val :=
  (Finset.mem_powersetCard.mp q.2.2.1.2).2

@[simp] theorem cSet_card (q : Support k H M) : (cSet q).card = q.1.1.2.2.1.val :=
  (Finset.mem_powersetCard.mp q.2.2.2.1.2).2

@[simp] theorem dSet_card (q : Support k H M) : (dSet q).card = q.1.1.2.2.2.val :=
  (Finset.mem_powersetCard.mp q.2.2.2.2.2).2

def aCount (q : Support k H M) : Fin 5 :=
  ⟨q.1.1.1.val + q.1.1.2.1.val, Nat.lt_succ_iff.mpr
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (le_of_eq q.1.2)))⟩

def outgroupPresent (q : Support k H M) : Bool :=
  decide (∃ j ∈ dSet q, j.val + 1 = M)

@[simp] def sortFinset {α : Type*} [LinearOrder α] (s : Finset α) : List α :=
  s.sort

def selectedList (q : Support k H M) : List (Fin k) := (pSet q).sort (· ≤ ·)

@[simp] theorem selected_length (q : Support k H M) :
    (selectedList q).length = q.1.1.1.val := by
  simp [selectedList]

def position (q : Support k H M) (i : Fin k) : Option (Fin 4) :=
  if hi : i ∈ selectedList q then
    some ⟨(selectedList q).idxOf i, Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hi)
      (Nat.le_trans (le_of_eq (selected_length q)) (Nat.le_of_lt_succ q.1.1.1.isLt))⟩
  else none

def truth (q : Support k H M) : Fin 4 :=
  rawState (smallCentral (aCount q) q.1.1.2.2.1 (outgroupPresent q))

def ballot (q : Support k H M) (i : Fin k) : Fin 4 :=
  match position q i with
  | none => truth q
  | some s => rawState (smallMoved (aCount q) q.1.1.2.2.1 (outgroupPresent q) s)

def siteProfileCost (q : Support k H M) (r : Fin 4) : ℚ :=
  ∑ i : Fin k, (delta (ballot q i) r : ℚ)

def profileCost (t : Support k H M → Fin 4) : ℚ := ∑ q, siteProfileCost q (t q)

end AstralRatio

-- Exact declarations from AstralRatio/Charts.lean
namespace AstralRatio
open AstralHierarchy
variable {α : Type*} [DecidableEq α]

def optComb (xs : List α) : Option (AstralHierarchy.Tree α) := prependOpt xs none

def fourSet (f : Fin 4 → α) : Finset α := Finset.univ.image f

theorem four_neZero : NeZero 4 := Nat.instNeZeroSucc

noncomputable def stateOn (t : Option (AstralHierarchy.Tree α)) (f : Fin 4 → α) : Fin 4 := by
  classical
  let slot := fun i : ℕ => @OfNat.ofNat (Fin 4) i (@Fin.instOfNat 4 four_neZero i)
  exact if OptDisplays t (f (slot 0)) (f (slot 1)) (f (slot 2)) (f (slot 3)) then slot 0 else
    if OptDisplays t (f (slot 0)) (f (slot 2)) (f (slot 1)) (f (slot 3)) then slot 1 else
    if OptDisplays t (f (slot 0)) (f (slot 3)) (f (slot 1)) (f (slot 2)) then slot 2 else slot 3

end AstralRatio

-- Exact declarations from AstralRatio/SupportCharts.lean
namespace AstralRatio
open AstralHierarchy
variable {k H m : ℕ}

abbrev Taxon (k H m : ℕ) := (Fin k ⊕ Fin H) ⊕ (Fin (m+1) ⊕ Fin (m+1))

def pTag (i : Fin k) : Taxon k H m := Sum.inl (Sum.inl i)

def bTag (i : Fin H) : Taxon k H m := Sum.inl (Sum.inr i)

def cTag (i : Fin (m+1)) : Taxon k H m := Sum.inr (Sum.inl i)

def dTag (i : Fin (m+1)) : Taxon k H m := Sum.inr (Sum.inr i)

def fullA (k H m : ℕ) : List (Taxon k H m) :=
  (List.finRange k).map pTag ++ (List.finRange H).map bTag

def fullC (k H m : ℕ) : List (Taxon k H m) := (List.finRange (m+1)).map cTag

def fullD (k H m : ℕ) : List (Taxon k H m) := (List.finRange (m+1)).map dTag

def tailD (k H m : ℕ) : List (Taxon k H m) :=
  ((List.finRange m).map Fin.castSucc).map dTag

def rootTaxon (k H m : ℕ) : Taxon k H m := dTag (Fin.last m)

def selectedA (q : Support k H (m+1)) : List (Taxon k H m) :=
  (selectedList q).map pTag ++ (sortFinset (bSet q)).map bTag

def selectedC (q : Support k H (m+1)) : List (Taxon k H m) :=
  ((cSet q).sort (· ≤ ·)).map cTag

def selectedD (q : Support k H (m+1)) : List (Taxon k H m) :=
  ((dSet q).sort (· ≤ ·)).map dTag

def quartetList (q : Support k H (m+1)) : List (Taxon k H m) :=
  selectedA q ++ selectedC q ++ selectedD q

@[simp] theorem selectedA_length (q : Support k H (m+1)) :
    (selectedA q).length = (aCount q).val := by
  rw [selectedA, List.length_append, List.length_map, List.length_map,
    selected_length, sortFinset, Finset.length_sort, bSet_card]
  rfl

@[simp] theorem selectedC_length (q : Support k H (m+1)) :
    (selectedC q).length = q.1.1.2.2.1.val := by simp [selectedC]

@[simp] theorem selectedD_length (q : Support k H (m+1)) :
    (selectedD q).length = q.1.1.2.2.2.val := by simp [selectedD]

theorem quartetList_length (q : Support k H (m+1)) : (quartetList q).length = 4 := by
  simpa [quartetList, aCount, countTotal, Nat.add_assoc] using q.1.2

def quartetEmbedding (q : Support k H (m+1)) (i : Fin 4) : Taxon k H m :=
  (quartetList q)[i.val]'(Nat.lt_of_lt_of_le i.isLt (le_of_eq (quartetList_length q).symm))

end AstralRatio

-- Exact declarations from AstralRatio/Construction.lean
namespace AstralRatio
open AstralHierarchy
variable {α : Type*} [DecidableEq α]

def relocated (tail : List α) (left right : AstralHierarchy.Tree α) (x : α) : AstralHierarchy.Tree α :=
  prepend tail (.fork left (.fork (.leaf x) right))

def central (tail : List α) (left right : AstralHierarchy.Tree α) : AstralHierarchy.Tree α :=
  prepend tail (.fork left right)

end AstralRatio

-- Exact declarations from AstralRatio/InstanceTrees.lean
namespace AstralRatio
open AstralHierarchy
variable {k H m : ℕ}

def treeOrLeaf {α : Type*} (fallback : α) (t : Option (AstralHierarchy.Tree α)) :
    AstralHierarchy.Tree α :=
  t.getD (.leaf fallback)

def Ainstance (k H m : ℕ) (hk : 2 ≤ k) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (pTag ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk⟩) (optComb (fullA k H m))

def Cinstance (k H m : ℕ) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (cTag ⟨0, Nat.zero_lt_succ m⟩) (optComb (fullC k H m))

def AminusInstance (k H m : ℕ) (_hk : 2 ≤ k) (i : Fin k) : AstralHierarchy.Tree (Taxon k H m) :=
  treeOrLeaf (pTag i) (optComb ((fullA k H m).filter (fun x => x ≠ pTag i)))

def centralInstance (k H m : ℕ) (hk : 2 ≤ k) : AstralHierarchy.Tree (Taxon k H m) :=
  central (tailD k H m) (Ainstance k H m hk) (Cinstance k H m)

def inputInstance (k H m : ℕ) (hk : 2 ≤ k) (i : Fin k) : AstralHierarchy.Tree (Taxon k H m) :=
  relocated (tailD k H m) (AminusInstance k H m hk i) (Cinstance k H m) (pTag i)

end AstralRatio

-- Exact declarations from AstralRatio/Score.lean
namespace AstralRatio
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def hamming {R : Type*} [DecidableEq R] (s t : Q → R) : ℚ :=
  ∑ q, if s q = t q then 0 else 1

end AstralRatio

-- Exact declarations from AstralRatio/Arithmetic.lean
namespace AstralRatio

def instanceOpt (k H M : ℕ) : ℚ :=
  (k : ℚ) * ((k : ℚ) + H - 1) * M^2 +
    2 * M * H * (k.choose 2 : ℚ) + 4 * M * (k.choose 3 : ℚ) +
    H * (k.choose 3 : ℚ) + 2 * (k.choose 4 : ℚ)

def instanceGap (k H M : ℕ) : ℚ :=
  ((H : ℚ) * ((k : ℚ) - 2) + ((k : ℚ) - 1) * ((k : ℚ) - 3)) * M^2

def ratio (k t : ℕ) : ℚ :=
  (instanceOpt k t t + instanceGap k t t) / instanceOpt k t t

def sharpFactor (k : ℕ) : ℚ := 2 - 2 / (k : ℚ)

end AstralRatio

-- Exact declarations from AstralRatio/Main.lean
namespace AstralRatio
open AstralHierarchy
variable {k H m : ℕ}

noncomputable def actualTable (t : AstralHierarchy.Tree (Taxon k H m)) : Support k H (m+1) → Fin 4 :=
  fun q => stateOn (some t) (quartetEmbedding q)

def IsPhylogenetic (t : AstralHierarchy.Tree (Taxon k H m)) : Prop :=
  Valid t ∧ leaves t = (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m)

def UnionEligible (hk : 2 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m)) : Prop :=
  IsPhylogenetic t ∧ ∀ S ∈ clusters t, ∃ i : Fin k, S ∈ clusters (inputInstance k H m hk i)

noncomputable def actualCost (t : AstralHierarchy.Tree (Taxon k H m)) : ℚ := profileCost (actualTable t)

noncomputable def treeDistance (s t : AstralHierarchy.Tree (Taxon k H m)) : ℚ :=
  hamming (actualTable s) (actualTable t)

end AstralRatio

-- END SHARED DEFINITIONS

namespace AstralRatioChallenge

open AstralHierarchy AstralRatio
variable {k H m : ℕ}

-- BEGIN TARGETS
theorem quartet_support_coverage (S : Finset (Taxon k H m)) (hS : S.card = 4) :
    ∃ q : Support k H (m+1), fourSet (quartetEmbedding q) = S := by
  sorry

theorem fourSet_embedding_injective :
    Function.Injective (fun q : Support k H (m+1) => fourSet (quartetEmbedding q)) := by
  sorry

theorem actualCost_distance_sum (hk : 2 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m)) :
    actualCost t = ∑ i : Fin k, treeDistance (inputInstance k H m hk i) t := by
  sorry

theorem central_instance_optimal (hk : 3 ≤ k) :
    IsPhylogenetic (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
    actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) = instanceOpt k H (m+1) ∧
    ∀ t : AstralHierarchy.Tree (Taxon k H m), IsPhylogenetic t →
      instanceOpt k H (m+1) ≤ actualCost t := by
  sorry

theorem restricted_instance_optimum (hk : 3 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0) :
    UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ∧
    actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) =
      instanceOpt k H (m+1) + instanceGap k H (m+1) ∧
    ∀ t : AstralHierarchy.Tree (Taxon k H m), UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) t →
      instanceOpt k H (m+1) + instanceGap k H (m+1) ≤ actualCost t := by
  sorry

theorem central_instance_unique (hk : 4 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m))
    (ht : IsPhylogenetic t) (heq : actualCost t = instanceOpt k H (m+1)) :
    clusters t = clusters (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk))) := by
  sorry

theorem restricted_instance_unique (hk : 4 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0)
    (t : AstralHierarchy.Tree (Taxon k H m)) (ht : UnionEligible (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk)) t)
    (heq : actualCost t = instanceOpt k H (m+1) + instanceGap k H (m+1)) :
    clusters t = clusters (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk)) i₀) := by
  sorry

theorem medoid_bound {X : Type*} (d : X → X → ℚ) (k : ℕ) (hk : 0 < k)
    (p : Fin k → X) (center : X)
    (hself : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ i : Fin k, (k : ℚ) * (∑ j, d (p i) (p j)) ≤
      2 * ((k : ℚ) - 1) * (∑ i, d (p i) center) := by
  sorry

theorem two_input_median {X : Type*} (d : X → X → ℚ) (s t center : X)
    (hself : ∀ x, d x x=0) (hsymm : ∀ x y, d x y=d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y+d y z) :
    d s s+d t s=d s t ∧ d s t ≤ d s center+d t center := by
  sorry

theorem two_input_positive_example :
    actualCost (inputInstance 2 0 0 (by decide) (0 : Fin 2))=1 := by
  sorry

theorem fixed_k_sharpness (k : ℕ) (hk : 3 ≤ k) (ε : ℚ) (hε : 0<ε) :
    ∃ H m : ℕ, ∃ i₀ : Fin k,
      i₀.val=0 ∧
      IsPhylogenetic (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
      UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ∧
      0 < actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
      (∀ t : AstralHierarchy.Tree (Taxon k H m), IsPhylogenetic t →
        actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ≤ actualCost t) ∧
      (∀ t : AstralHierarchy.Tree (Taxon k H m), UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) t →
        actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ≤ actualCost t) ∧
      sharpFactor k - ε <
        actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) /
          actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) := by
  sorry

theorem sharp_finite_gap (k t : ℕ) (hk : 3≤k) (ht : 1≤t) :
    0<sharpFactor k-ratio k t ∧
    sharpFactor k-ratio k t<((k : ℚ)-1)^2/((k : ℚ)*t) ∧
    ((k : ℚ)-1)^2/((k : ℚ)*t)<(k : ℚ)/t := by
  sorry

theorem quadratic_actual_ratio (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (Taxon k (k^2) (k^2-1))=k+3*k^2 ∧
    (2 : ℚ)-3/k <
      actualCost (inputInstance k (k^2) (k^2-1) (Nat.le_trans (Nat.le_succ 2) hk) ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩) /
        actualCost (centralInstance k (k^2) (k^2-1) (Nat.le_trans (Nat.le_succ 2) hk)) := by
  sorry

-- END TARGETS

end AstralRatioChallenge
