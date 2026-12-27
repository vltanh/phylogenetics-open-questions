module

public import Mathlib

@[expose] public section

namespace IncompleteDistance

open scoped BigOperators

abbrev Clade (n : ℕ) := Finset (Fin n)
abbrev Mask (n : ℕ) := Finset (Fin n × Fin n)
abbrev Distance (n : ℕ) := Fin n → Fin n → ℝ

structure Tree (n : ℕ) (anchor : Fin n) where
  clades : Finset (Clade n)
  height : Clade n → ℝ

def rest {n : ℕ} (a : Fin n) : Clade n := Finset.univ.erase a

def Tree.Valid {n : ℕ} {a : Fin n} (T : Tree n a) («λ» : ℝ) : Prop :=
  rest a ∈ T.clades ∧ 0 < T.height (rest a) ∧
  (∀ x ≠ a, {x} ∈ T.clades) ∧
  (∀ C ∈ T.clades, C.Nonempty ∧ C ⊆ rest a) ∧
  (∀ C ∈ T.clades, ∀ D ∈ T.clades, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) ∧
  (∀ C ∈ T.clades, 1 < C.card → ∃ L ∈ T.clades, ∃ R ∈ T.clades,
    L ∪ R = C ∧ Disjoint L R) ∧
  (∀ C ∈ T.clades, ∀ D ∈ T.clades, C ⊂ D →
    T.height D < T.height C ∧ (1 < C.card → «λ» ≤ T.height C - T.height D))

def Tree.lca {n : ℕ} {a : Fin n} (T : Tree n a) (x y : Fin n) : Clade n :=
  (T.clades.filter (fun C => x ∈ C ∧ y ∈ C)).inf id

def Tree.distance {n : ℕ} {a : Fin n} (T : Tree n a) : Distance n :=
  fun x y =>
    if x = y then 0
    else if x = a then T.height {y}
    else if y = a then T.height {x}
    else T.height {x} + T.height {y} - 2 * T.height (T.lca x y)

def observed {n : ℕ} (E : Mask n) (x y : Fin n) : Prop :=
  (x,y) ∈ E ∨ (y,x) ∈ E

def matchingMissing {n : ℕ} (E : Mask n) : Prop :=
  ∀ x y z : Fin n, [x, y, z].Nodup →
    ¬(¬ observed E x y ∧ ¬ observed E x z)

def complete {n : ℕ} (E : Mask n) : Prop :=
  ∀ x y : Fin n, x ≠ y → observed E x y

def noise {n : ℕ} (E : Mask n) (D d : Distance n) (ε : ℝ) : Prop :=
  ∀ x y : Fin n, x ≠ y → observed E x y → |D x y - d x y| ≤ ε

def symmetric {n : ℕ} (D : Distance n) : Prop :=
  ∀ x y, D x y = D y x

def anchorCover {n : ℕ} {a : Fin n} (E : Mask n) (T : Tree n a) : Prop :=
  (∀ x ≠ a, observed E a x) ∧ ∀ C ∈ T.clades, 1 < C.card →
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ observed E x y ∧ T.lca x y = C

noncomputable def similarity {n : ℕ} (D : Distance n) (a x y : Fin n) : ℝ :=
  (D a x + D a y - D x y)/2

noncomputable def mergeComponent {n : ℕ} (a : Fin n) (E : Mask n) (D : Distance n)
    (θ : ℝ) (x : Fin n) : Clade n := by
  classical
  exact (rest a).filter (fun y => Relation.ReflTransGen
    (fun u v => u ≠ a ∧ v ≠ a ∧ u ≠ v ∧ observed E u v ∧ θ ≤ similarity D a u v) x y)

inductive Resolution
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq

noncomputable def smallest (s t u : ℝ) : Resolution := by
  classical
  exact if s ≤ t ∧ s ≤ u then .ab_cd else if t ≤ u then .ac_bd else .ad_bc

noncomputable def pairSums {n : ℕ} (E : Mask n) (D : Distance n) (p q r s : Fin n) :
    Option ℝ := by
  classical
  exact if observed E p q ∧ observed E r s then some (D p q + D r s) else none

noncomputable def decideQuartet {n : ℕ} (E : Mask n) (D : Distance n) («λ» : ℝ)
    (a b c d : Fin n) : Option Resolution := by
  classical
  exact match pairSums E D a b c d, pairSums E D a c b d, pairSums E D a d b c with
  | some s, some t, some u => some (smallest s t u)
  | none, some t, some u =>
      some (if |t-u| ≤ «λ» then .ab_cd else if t < u then .ac_bd else .ad_bc)
  | some s, none, some u =>
      some (if |s-u| ≤ «λ» then .ac_bd else if s < u then .ab_cd else .ad_bc)
  | some s, some t, none =>
      some (if |s-t| ≤ «λ» then .ad_bc else if s < t then .ab_cd else .ac_bd)
  | _, _, _ => none

end IncompleteDistance

namespace IncompleteDistanceChallenge

open IncompleteDistance

theorem universalMask {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (gap : ℝ) (positive : 0 < gap) :
    matchingMissing E ↔
      ∀ T U : Tree n a, T.Valid gap → U.Valid gap →
        noise E T.distance U.distance 0 → T.clades = U.clades := by
  sorry

theorem matchingQuartet {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (_symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/4) (matching : matchingMissing E)
    (accuracy : noise E D T.distance ε) (b c d : Fin n)
    (distinct : [a,b,c,d].Nodup) :
    decideQuartet E D gap a b c d = decideQuartet Finset.univ T.distance gap a b c d := by
  sorry

theorem matchingSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (_matching : matchingMissing E) (missing : ¬ complete E)
    (gap : ℝ) (positive : 0 < gap) :
    ∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise E D T.distance (gap/4) ∧
      noise E D U.distance (gap/4) := by
  sorry

theorem completeSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (gap : ℝ) (positive : 0 < gap) :
    (∀ (T U : Tree n a) (D : Distance n) (ε : ℝ), T.Valid gap → U.Valid gap →
      ε < gap/2 → noise Finset.univ D T.distance ε →
      noise Finset.univ D U.distance ε → T.clades = U.clades) ∧
    (∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise Finset.univ D T.distance (gap/2) ∧
      noise Finset.univ D U.distance (gap/2)) := by
  sorry

theorem anchorComponents {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/3) (covered : anchorCover E T)
    (accuracy : noise E D T.distance ε) :
    ∀ C : Clade n, C ∈ T.clades ↔
      ∃ x ≠ a, ∃ θ : ℝ, C = mergeComponent a E D θ x := by
  sorry

theorem anchorHeight {n : ℕ} {a : Fin n} (T : Tree n a) (D : Distance n)
    (E : Mask n) (gap ε : ℝ) (_valid : T.Valid gap)
    (covered : anchorCover E T) (accuracy : noise E D T.distance ε)
    (x y : Fin n) (distinct : [a,x,y].Nodup) (obs : observed E x y) :
    |similarity D a x y - T.height (T.lca x y)| ≤ 3*ε/2 := by
  sorry

theorem anchorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/3) ∧ noise E D U.distance (gap/3) := by
  sorry

theorem anchorExactWeights {n : ℕ} {a : Fin n} (T : Tree n a)
    (E : Mask n) (pos : T.Valid 0) (seen : ∀ x ≠ a, observed E a x) :
    anchorCover E T ↔
    ∀ U : Tree n a, U.Valid 0 → U.clades = T.clades →
      noise E T.distance U.distance 0 →
        ∀ C ∈ T.clades, T.height C = U.height C := by
  sorry

theorem matchingUnique {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (v : T.Valid gap) (w : U.Valid gap)
    (small : ε < gap/4) (matching : matchingMissing E)
    (acc : noise E D T.distance ε) (acc' : noise E D U.distance ε) :
    T.clades = U.clades := by
  sorry

theorem anchorCompetitor {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (covered : anchorCover E T) (small : ε < gap/6)
    (acc : noise E D T.distance ε) (other : noise E D U.distance ε) :
    T.clades = U.clades := by
  sorry

theorem competitorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/6) ∧ noise E D U.distance (gap/6) := by
  sorry

theorem anchorCertificate {n : ℕ} {a : Fin n} (T U : Tree n a) (F E : Mask n)
    (D : Distance n) (gap ε c : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (sub : F ⊆ E) (covered : anchorCover F T) (shift : 0 ≤ c) (small : 3*ε < gap)
    (fit : ∀ x y, x ≠ y → observed F x y → T.distance x y = D x y + 2*c)
    (other : noise E D U.distance ε) : T.clades = U.clades := by
  sorry

theorem certificateSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (gap/3) := by
  sorry

end IncompleteDistanceChallenge
