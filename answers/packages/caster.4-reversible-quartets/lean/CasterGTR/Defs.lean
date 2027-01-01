/-
Sources and their probability law follow formal-phylogenetics/lean4-wastral
(f3f51d358c25d9c38dd13174068099213f166707, Apache-2.0).
The pattern probabilities and full coalescent definitions are adapted from formal-phylogenetics/lean4-caster
(6911189d039b746e16dbf28a315fe186d71cf9ef, Apache-2.0).
-/
module

public import Mathlib

set_option autoImplicit false

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CasterGTRStatement

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix.Norms.Operator
variable {α X : Type*} [Fintype α] [DecidableEq α] [DecidableEq X]
abbrev Leaves := Fin 4
abbrev Pattern (α : Type*) := Leaves → α

def P (Q : Matrix α α ℝ) (x : ℝ) := NormedSpace.exp (x • Q)
def mate : Leaves → Fin 3 → Leaves := ![![1,2,3], ![0,3,2], ![3,0,1], ![2,1,0]]

def prob (π : α → ℝ) (Q : Matrix α α ℝ) (a b c d x : ℝ) (i j k l : α) :=
  ∑ u, ∑ v, π u * P Q a u i * P Q b u j * P Q x u v * P Q c v k * P Q d v l

def mean (π : α → ℝ) (Q : Matrix α α ℝ) (W : Pattern α → ℝ)
    (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    prob π Q (s 0) (s (mate 0 q)) (s (mate 0 (q+1))) (s (mate 0 (q+2))) x a b c d *
    W (![![a,b,c,d], ![a,d,b,c], ![a,c,d,b]] q)

def pairMean (π : α → ℝ) (Q : Matrix α α ℝ) (a b c d x : ℝ)
    (W : α × α → α × α → α × α → α × α → ℝ) :=
  let p := prob π Q a b c d x
  ∑ i, ∑ j, ∑ k, ∑ l, (p i.1 j.1 k.1 l.1 * p i.2 j.2 k.2 l.2) * W i j k l

def ordered (π : α → ℝ) (a b c d : α × α) : ℝ :=
  if a.1 = c.2 ∧ b.1 = d.2 then 1 / (π a.1 * π b.1) else 0
def matchWeight (π : α → ℝ) (a b c d : α × α) : ℝ :=
  (ordered π a b c d + ordered π a b d c + ordered π c d a b + ordered π c d b a) / 4

def Mode (Q : Matrix α α ℝ) (r : ℝ) (f : α → ℝ) := ∀ i, ∑ j, Q i j * f j = -r * f i
def RepeatedRate (Q : Matrix α α ℝ) : Prop :=
  ∃ r f g, Mode Q r f ∧ Mode Q r g ∧ LinearIndependent ℝ ![f,g]
def Visible (Q : Matrix α α ℝ) (f g : α → ℝ) : Prop :=
  ∃ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j ∧ f i * g j - f j * g i ≠ 0

def weight (f g : α → ℝ) (a b c d : α) : ℝ :=
  f a * f b * g c * g d + g a * g b * f c * f d
def difference (f g : α → ℝ) (z : Pattern α) : ℝ :=
  weight f g (z 0) (z 1) (z 2) (z 3) - weight f g (z 0) (z 2) (z 1) (z 3)
def gap (π : α → ℝ) (Q : Matrix α α ℝ) (r : ℝ) (f g : α → ℝ) (L x : ℝ) :=
  Real.exp (-(r * L)) * ∑ i, ∑ j, π i * P Q x i j * (f i * g j - f j * g i) ^ 2

/-- Above the species root use row 2 of the clock and pair arrays. -/
abbrev Sources := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3) × (Fin 3 → Fin 6)
def sourcesLaw : Measure Sources :=
  (Measure.pi fun _ : Fin 3 => Measure.pi fun k : Fin 3 =>
      expMeasure (((k.val + 2).choose 2 : ℕ) : ℝ)).prod
    ((Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))).prod
      (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6))))

abbrev Raw := Fin 3 × (Leaves → ℝ) × ℝ
abbrev Late := Fin 3 × Sources
abbrev Trial := ℝ × ℝ × Late
abbrev Draw := ℝ × Trial

def late : Measure Late := (uniformOn Set.univ).prod sourcesLaw
def trial : Measure Trial := (expMeasure 3).prod ((expMeasure 1).prod late)
def law : Measure Draw := (expMeasure 1).prod trial

def shift (s : Leaves → ℝ) (i : Leaves) (x : ℝ) : Leaves → ℝ :=
  fun j => s j + if j = i then x else 0

def ingroup (s : Leaves → ℝ) (o : Leaves) (x : ℝ) : Leaves → ℝ :=
  fun j => s j + if j = o then 0 else x

def attach (g : Raw) (s : Leaves → ℝ) (x : ℝ) : Raw :=
  (g.1, s + g.2.1, x + g.2.2)

def lastThree (q : Fin 3) (i j : Leaves) (r : ℝ) (ω : Sources) : Raw :=
  let u := r * ω.1 2 1
  let t := 2*r * ω.1 2 0
  let last := ω.2.1 2
  (q, fun k => if k = i then u + (if last = 1 then t else 0)
          else if k = j then u + (if last = 2 then t else 0) else 0,
   u + if last = 0 then t else 0)

def lastFour (o : Leaves) (r : ℝ) (ω : Sources) : Raw :=
  let q : Fin 3 := Fin.ofNat 3 (ω.2.2 2).val
  let first := (ω.2.2 2).val < 3
  let i := if first then o else mate o (q+1)
  let j := if first then mate o q else mate o (q+2)
  attach (lastThree q i j r ω) (fun _ => r * ω.1 2 2) 0

def finish (o : Leaves) (q : Fin 3) (s : Leaves → ℝ) (x r t v : ℝ)
    (ω : Sources) : Raw :=
  let j := mate o q
  if v < t then
    (q, shift (shift s j (r*v)) o (r*(t-v)+2*r*ω.1 2 0), x + r*v)
  else attach (lastThree q o j r ω) (shift s j (r*t)) (x + r*t)

def boundary (o : Leaves) (s : Leaves → ℝ) (r T : ℝ) (a : Trial) : Raw :=
  let u := a.1
  let v := a.2.1
  let q := a.2.2.1
  let ω := a.2.2.2
  if u < T then finish o q (ingroup s o (r*u)) 0 r (T-u) v ω
  else attach (lastFour o r ω) (ingroup s o (r*T)) 0

def width (τ : ℝ) (n : ℕ) : ℝ := τ / ((n : ℝ) + 2)

def draw (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ) (a : Draw) : Raw :=
  let q : Fin 3 := if b then 0 else 1
  let s := fun i => if i = o then v i * (τ+T) else
    if i = mate o q then v i * τ else v i * (τ-h) + r * min a.1 h
  if a.1 < h then finish o q s (r*(h-a.1)) r T a.2.2.1 a.2.2.2.2
  else boundary o s r T a.2

def oriented (b : Bool) (z : ℝ) := if b then z else -z

def locus [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ) (b : Bool) (o : Leaves)
    (v : Leaves → ℝ) (r τ T : ℝ) (n : ℕ) : Measure (Pattern α) :=
  ∑ z, ENNReal.ofReal (∫ a, let g := draw b o v r τ T (width τ n) a
                            mean π Q (fun y => if z = y then 1 else 0) g.1 g.2.1 g.2.2 ∂law) •
    Measure.dirac z

def data [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ) (b : Bool) (o : Leaves)
    (v : Leaves → ℝ) (r τ T : ℝ) (n : ℕ) :=
  Measure.infinitePi (fun _ : ℕ => locus π Q b o v r τ T n)

def Wins [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ)
    (v : Leaves → ℝ) (r : ℝ) (W : Pattern α → ℝ) : Prop :=
  ∀ b o τ T, 0 < τ → 0 < T → ∀ n, Tendsto (fun k =>
    data π Q b o v r τ T n {g | 0 < ∑ i ∈ range k, oriented b (W (g i))}) atTop (𝓝 1)

/-- A caterpillar with middle age n+2 and adjacent gaps one.
The permutation sends positions to taxon labels. All rates at a
locus have the same hidden multiplier. -/
def atSpeed [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ)
    (v : Leaves → ℝ) (e : Equiv.Perm Leaves) (n : ℕ) (g : ℝ) : Measure (Pattern α) :=
  let r := g / ((n : ℝ) + 2)
  (locus π Q true 3 (fun i => r * v (e i)) r ((n : ℝ)+2) 1 n).map
    (fun p => p ∘ e.symm)

def speedLaw [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ)
    (v : Leaves → ℝ) (e : Equiv.Perm Leaves) (n : ℕ) {k : ℕ}
    (g w : Fin k → ℝ) : Measure (Pattern α) :=
  ∑ j, ENNReal.ofReal (w j) • atSpeed π Q v e n (g j)

def EqualLaws [MeasurableSpace α] (π : α → ℝ) (Q : Matrix α α ℝ) (ε : ℝ) : Prop :=
  ∃ (v : Leaves → ℝ) (k : ℕ) (g : Fin k → ℝ),
    (∀ i, v i ∈ Set.Ioo (1-ε) (1+ε)) ∧ (∀ j, g j ∈ Set.Ioo (1-ε) (1+ε)) ∧
    ∀ᶠ n in atTop, ∃ w : Equiv.Perm Leaves → Fin k → ℝ,
      (∀ e, (∀ j, 0 < w e j) ∧ ∑ j, w e j = 1 ∧ ∑ j, w e j * g j = 1) ∧
      (∀ e, IsProbabilityMeasure (speedLaw π Q v e n g (w e))) ∧
      ∀ e e', speedLaw π Q v e n g (w e) = speedLaw π Q v e' n g (w e') ∧
        Measure.infinitePi (fun _ : ℕ => speedLaw π Q v e n g (w e)) =
          Measure.infinitePi (fun _ : ℕ => speedLaw π Q v e' n g (w e'))

def composition : Fin 4 → ℝ := ![1/10,2/10,3/10,4/10]

def entries : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-90,14,12,64; 7,-65,54,4; 4,36,-64,24; 16,2,18,-36]

def exampleQ : Matrix (Fin 4) (Fin 4) ℝ :=
  entries.map (Int.cast : ℤ → ℝ)

def event (i j u v : α) : ℝ := if i = u ∧ j = v then 1 else 0
def empirical (z : ℕ → X → α) (n : ℕ) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => (∑ k ∈ range n, event i j (z k x) (z k y)) / n
def observed (z : ℕ → X → α) (n : ℕ) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => empirical z n x y i j / ∑ u, empirical z n x y i u
def ratio (A B C : Matrix α α ℝ) : ℝ := (A⁻¹ * B * C⁻¹).trace
def site (z : ℕ → X → α) (n : ℕ) (r : X) (w : X → α) (x y : X) :=
  if x = r ∨ y = r ∨ x = y then 0 else
    ratio (observed z n x r)
      (Matrix.of fun i j => event i j (w x) (w y) / ∑ u, empirical z n x r i u)
      (observed z n y r)

end CasterGTRStatement

namespace CasterGTRStatement.TreeModel

open Finset MeasureTheory ProbabilityTheory
open scoped Classical Matrix.Norms.Operator

/-! ### Trees -/

section Trees

variable {X : Type*} [Fintype X] [DecidableEq X]

def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

def parentCluster (H : Finset (Finset X)) (A : Finset X) : Finset X :=
  (H.filter (A ⊂ ·)).inf id

def unroot (G : Finset (Finset X)) : Finset (Finset X) :=
  G.erase univ ∪ (G.erase univ).image compl

def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

def quartetWeight {α : Type*} (w : α → α → α → α → ℝ) (s : QuartetTree X) (m : X → α) : ℝ :=
  (1 / 8) * ∑ abcd : X × X × X × X,
    if ({abcd.1, abcd.2.1} ∈ s.val ∧ {abcd.2.2.1, abcd.2.2.2} ∈ s.val ∧ abcd.1 ≠ abcd.2.1 ∧
        abcd.2.2.1 ≠ abcd.2.2.2 ∧ ({abcd.1, abcd.2.1} : Finset X) ≠ {abcd.2.2.1, abcd.2.2.2})
    then w (m abcd.1) (m abcd.2.1) (m abcd.2.2.1) (m abcd.2.2.2) else 0

structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

def SpeciesTree.IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ A.card → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

end Trees

inductive RootedTree (X : Type*) where
  | leaf (x : X)
  | node (l r : RootedTree X)

namespace RootedTree

variable {X : Type*} [DecidableEq X]

def leaves : RootedTree X → List X
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

def leafSet (t : RootedTree X) : Finset X := t.leaves.toFinset

def clusters : RootedTree X → Finset (Finset X)
  | leaf x => {{x}}
  | node l r => insert (l.leafSet ∪ r.leafSet) (l.clusters ∪ r.clusters)

end RootedTree

structure TimedTree (X : Type*) where
  tree : RootedTree X
  height : Finset X → ℝ

namespace TimedTree

variable {X : Type*} [DecidableEq X]

def leaf (x : X) (h : ℝ) : TimedTree X := ⟨.leaf x, fun _ => h⟩

def join (u v : TimedTree X) (t : ℝ) : TimedTree X where
  tree := .node u.tree v.tree
  height C :=
    if C = u.tree.leafSet ∪ v.tree.leafSet then t
    else if C ∈ u.tree.clusters then u.height C else v.height C

def parentHeight (T : TimedTree X) (C : Finset X) : ℝ :=
  sInf (T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D})

end TimedTree

/-! ### The multispecies coalescent with coalescence times -/

section Coalescent

variable {X : Type*} [DecidableEq X]

def lineagePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

def mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) : List (TimedTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [u.join v t]
  | _, _ => ls

def coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ℕ → ℝ → List (TimedTree X) → List (TimedTree X)
  | 0, _, ls => ls
  | steps + 1, t, ls =>
    if 2 ≤ ls.length ∧ ((t + wait ls.length : ℝ) : WithTop ℝ) < top then
      let p := (lineagePairs ls.length).getD (pick ls.length) (0, 1)
      coalesceIn wait pick top steps (t + wait ls.length)
        (mergeLineages ls p.1 p.2 (t + wait ls.length))
    else ls

def coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) : List (TimedTree X) :=
  coalesceIn wait pick top ls.length t ls

end Coalescent

def coalescenceRate (n : ℕ) : ℝ := (n.choose 2 : ℕ)

section Sources

variable (X : Type*) [Fintype X]

abbrev MSCSources : Type _ :=
  (Finset X → Fin (Fintype.card X) → ℝ) ×
    (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2))

def mscSourcesLaw : Measure (MSCSources X) :=
  (Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
      expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
    (Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))

variable {X}

def MSCSources.wait (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then ω.1 A ⟨n - 2, h.2⟩ else 0

def MSCSources.pick (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then (ω.2 A ⟨n - 2, h.2⟩ : ℕ) else 0

end Sources

section MSC

variable {X : Type*} [Fintype X] [DecidableEq X]

def speciesHeight (σ : SpeciesTree X) (S : Finset X) : ℝ :=
  -∑ B ∈ σ.clusters with S ⊆ B ∧ B ≠ univ, σ.length B

def populationTop (σ : SpeciesTree X) (A : Finset X) : WithTop ℝ :=
  if A = univ then ⊤ else ((speciesHeight σ A + σ.length A : ℝ) : WithTop ℝ)

def mscLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) : List (TimedTree X) :=
  coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
    ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
      (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1)
termination_by A.card
decreasing_by
  rename_i B
  have hB := (Finset.mem_filter.1 (Finset.mem_toList.1 B.2)).2.1
  exact Finset.card_lt_card hB

def mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) : TimedTree X :=
  (mscLineages σ ω univ).headD (.leaf (σ.nonempty_of_mem univ σ.univ_mem).choose 0)

abbrev MSCRateField (X : Type*) : Type _ := Finset X → ℝ → ℝ

def mscBranchAt (σ : SpeciesTree X) (C : Finset X) (h : ℝ) : Finset X :=
  (σ.clusters.filter fun D => C ⊆ D ∧ speciesHeight σ D ≤ h).sup id

def mscSuLength (σ : SpeciesTree X) (ρ : MSCRateField X) (T : TimedTree X) (C : Finset X) : ℝ :=
  ∫ h in T.height C..T.parentHeight C, ρ (mscBranchAt σ C h) h

def treePatternProb {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (Finset X)) (len : Finset X → ℝ)
    (π : α → ℝ) (Q : Matrix α α ℝ) (x : X → α) : ℝ :=
  ∑ s : H → α,
    if ∀ (a : X) (h : {a} ∈ H), s ⟨{a}, h⟩ = x a then
      (if h : (univ : Finset X) ∈ H then π (s ⟨univ, h⟩) else 0) *
        ∏ A : H, if hA : A.1 ≠ univ ∧ parentCluster H A.1 ∈ H then
          NormedSpace.exp (len A.1 • Q) (s ⟨parentCluster H A.1, hA.2⟩) (s A) else 1
    else 0

end MSC

variable {Ω X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [mΩ : MeasurableSpace Ω]

structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (ρ : Ω' → MSCRateField X) :
    Prop where
  probability : IsProbabilityMeasure ν
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  pos : ∀ ω D h, 0 < ρ ω D h
  intervalIntegrable : ∀ ω D a b, IntervalIntegrable (ρ ω D) volume a b

structure Independent (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (m : Finset X → MeasurableSpace Ω) : Prop where
  sub : ∀ D, m D ≤ mΩ
  ind : iIndep m ν
  localMeasurable : ∀ D, Measurable[(m D).prod inferInstance] fun p : Ω × ℝ => ρ p.1 D p.2

def patternMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
/-- `S` is the only binary tree of largest score. -/
def IsUniqueMax (score : Finset (Finset X) → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ T, IsBinaryTree T → T ≠ S → score T < score S

def siteMass (σ : SpeciesTree X) (ρ : Ω → MSCRateField X) (π : Ω → α → ℝ)
    (Q : Ω → Matrix α α ℝ) (p : MSCSources X × Ω) (x : X → α) : ℝ :=
  treePatternProb (mscGeneTree σ p.1).tree.clusters
    (mscSuLength σ (ρ p.2) (mscGeneTree σ p.1)) (π p.2) (Q p.2) x

def pairMass (σ : SpeciesTree X) (ρ : Ω → MSCRateField X) (π : Ω → α → ℝ)
    (Q : Ω → Matrix α α ℝ) (p : MSCSources X × Ω) (x : X → α × α) : ℝ :=
  siteMass σ ρ π Q p (fun i => (x i).1) * siteMass σ ρ π Q p (fun i => (x i).2)

def firstFrequency (a : X) (y : ℕ → X → α × α) (n : ℕ) (i : α) : ℝ :=
  (∑ k ∈ range n, if (y k a).1 = i then (1:ℝ) else 0) / n

def fit (K : X → X → ℝ) (q : QuartetTree X) :=
  quartetWeight (fun a b c d => (K a b + K b a) / 2 + (K c d + K d c) / 2) q id

variable [MeasurableSpace α]

def geneLaw (σ : SpeciesTree X) (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (π : α → ℝ) (Q : Matrix α α ℝ) : Measure ((MSCSources X × Ω) × (X → α)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod (patternMeasure (siteMass σ ρ (fun _ => π) (fun _ => Q) p))

def pairLaw (σ : SpeciesTree X) (ν : Measure Ω) (ρ : Ω → MSCRateField X)
    (π : Ω → α → ℝ) (Q : Ω → Matrix α α ℝ) :
    Measure ((MSCSources X × Ω) × (X → α × α)) :=
  ((mscSourcesLaw X).prod ν).bind fun p =>
    (Measure.dirac p).prod (patternMeasure (pairMass σ ρ π Q p))

/-- A binary species tree with divergence ages τ−τ/(n+2), τ, τ+T. -/
def speciesCat {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) : SpeciesTree Leaves where
  clusters := {{0},{1},{2},{3},{0,1},{0,1,2},univ}
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun D =>
    if D = {0} ∨ D = {1} then τ-width τ n else if D = {2} then τ else if D = {3} then τ+T
    else if D = {0,1} then width τ n else T
  length_pos _ _ _ := by
    have hw : 0 < width τ n := by unfold width; positivity
    have hs : width τ n < τ := div_lt_self hτ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    split_ifs <;> linarith

/-- The cherry occupies positions 0 and 1, the outgroup position 3. -/
def taxon (b : Bool) (o : Leaves) : Equiv.Perm Leaves :=
  let q : Fin 3 := if b then 0 else 1
  let f := ![mate o (q+2), mate o (q+1), mate o q, o]
  Equiv.ofBijective f (by
    suffices ∀ (q : Fin 3) (o : Leaves), Function.Bijective
        ![mate o (q+2), mate o (q+1), mate o q, o] from this q o
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

def catField (v : Leaves → ℝ) (r : ℝ) (b : Bool) (o : Leaves) : Unit → MSCRateField Leaves :=
  fun _ D _ => if D = {0} then v (taxon b o 0) else if D = {1} then v (taxon b o 1)
    else if D = {2} then v (taxon b o 2) else if D = {3} then v (taxon b o 3) else r

/-- The generating tree ab|cd, the competitor ac|bd and a hidden binary multiplier. -/
def balanced {δ : ℝ} (hδ : 0 < δ) : SpeciesTree (Fin 4) where
  clusters := {univ, {0,1}, {2,3}, {0}, {1}, {2}, {3}}
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun D => if D.card = 1 then 1 else δ
  length_pos _ _ _ := by split <;> positivity

def other : Finset (Finset (Fin 4)) :=
  unroot {univ, {0,2}, {1,3}, {0}, {1}, {2}, {3}}

def shared (L H u g₀ g₁ : ℝ) : Bool → MSCRateField (Fin 4) :=
  fun ω D _ => (if ω then g₁ else g₀) *
    (if D = {0} ∨ D = {2} then L else if D = {1} ∨ D = {3} then H else u)

def coin : Measure Bool := uniformOn Set.univ

end CasterGTRStatement.TreeModel
-- END SHARED DEFINITIONS
