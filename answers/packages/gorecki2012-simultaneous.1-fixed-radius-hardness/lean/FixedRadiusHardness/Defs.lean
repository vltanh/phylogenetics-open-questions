import Mathlib

namespace FixedRadiusHardness

inductive Tree (A : Type*)
  | leaf : A → Tree A
  | fork : Tree A → Tree A → Tree A
  deriving DecidableEq

variable {A : Type*}

def tips : Tree A → ℕ
  | .leaf _ => 1
  | .fork a b => tips a + tips b

def height : Tree A → ℕ
  | .leaf _ => 0
  | .fork a b => max (height a) (height b) + 1

def labels [DecidableEq A] : Tree A → Finset A
  | .leaf a => {a}
  | .fork a b => labels a ∪ labels b

def Valid [DecidableEq A] : Tree A → Prop
  | .leaf _ => True
  | .fork a b => Valid a ∧ Valid b ∧ Disjoint (labels a) (labels b)

/-- A species tree has one tip per species. Gene trees use the same datatype
without the validity restriction and therefore allow repeated species. -/
structure Species (A : Type*) [DecidableEq A] where
  tree : Tree A
  valid : Valid tree
  full : ∀ a, a ∈ labels tree

abbrev Path := List Bool

def address [DecidableEq A] : Tree A → A → Path
  | .leaf _, _ => []
  | .fork a b, x =>
      if x ∈ labels a then false :: address a x else true :: address b x

def lcp : Path → Path → Path
  | [], _ => []
  | _, [] => []
  | a :: p, b :: q => if a = b then a :: lcp p q else []

def lca (addr : A → Path) : Tree A → Path
  | .leaf a => addr a
  | .fork a b => lcp (lca addr a) (lca addr b)

def dup (p q : Path) : ℝ :=
  if lcp p q = p ∨ lcp p q = q then 1 else 0

def loss (p q : Path) : ℝ :=
  (p.length : ℝ) + q.length - 2 * (lcp p q).length - 2 * (1 - dup p q)

def «local» (d l : ℝ) (p q : Path) : ℝ := d * dup p q + l * loss p q

/-- Literal LCA duplication/loss score. The root has no extra stem loss. -/
def cost (d l : ℝ) (addr : A → Path) : Tree A → ℝ
  | .leaf _ => 0
  | .fork a b => cost d l addr a + cost d l addr b + «local» d l (lca addr a) (lca addr b)

def unitLocal (p q : Path) : ℤ :=
  (p.length : ℤ)+q.length-2*(lcp p q).length+
    if lcp p q = p ∨ lcp p q = q then 1 else -2

def unitCost (addr : A → Path) : Tree A → ℤ
  | .leaf _ => 0
  | .fork a b => unitCost addr a+unitCost addr b+unitLocal (lca addr a) (lca addr b)

/-- Scores from rooting on the attachment edge of t, or any edge inside t,
with c the rooted complementary component. This is a literal edge traversal. -/
def RootCostWith (d l : ℝ) (addr : A → Path) : Tree A → Tree A → ℝ → Prop
  | .leaf a, c, x => x = cost d l addr (.fork (.leaf a) c)
  | .fork a b, c, x =>
      x = cost d l addr (.fork (.fork a b) c) ∨
      RootCostWith d l addr a (.fork b c) x ∨
      RootCostWith d l addr b (.fork a c) x

def RootCost (d l : ℝ) (addr : A → Path) : Tree A → ℝ → Prop
  | .leaf _, x => x = 0
  | .fork a b, x => RootCostWith d l addr a b x ∨ RootCostWith d l addr b a x

noncomputable def bestWith (d l : ℝ) (addr : A → Path) : Tree A → Tree A → ℝ
  | .leaf a, c => cost d l addr (.fork (.leaf a) c)
  | .fork a b, c => min (cost d l addr (.fork (.fork a b) c))
      (min (bestWith d l addr a (.fork b c)) (bestWith d l addr b (.fork a c)))

noncomputable def bestRoot (d l : ℝ) (addr : A → Path) : Tree A → ℝ
  | .leaf _ => 0
  | .fork a b => min (bestWith d l addr a b) (bestWith d l addr b a)

inductive TreeIso : Tree A → Tree A → Prop
  | leaf (a : A) : TreeIso (.leaf a) (.leaf a)
  | fork {a a' b b' : Tree A} : TreeIso a a' → TreeIso b b' →
      TreeIso (.fork a b) (.fork a' b')
  | swap {a a' b b' : Tree A} : TreeIso a a' → TreeIso b b' →
      TreeIso (.fork a b) (.fork b' a')

/-- Two rooted encodings of one unrooted leaf-labelled binary tree.
The generators are unordered rooted isomorphism and moving a root over one
incident branching vertex. Transitivity permits all edge rootings. -/
inductive RootEq : Tree A → Tree A → Prop
  | refl (t : Tree A) : RootEq t t
  | iso {t u : Tree A} : TreeIso t u → RootEq t u
  | rotate (a b c : Tree A) : RootEq (.fork (.fork a b) c) (.fork a (.fork b c))
  | symm {t u : Tree A} : RootEq t u → RootEq u t
  | trans {t u v : Tree A} : RootEq t u → RootEq u v → RootEq t v

/-- One unrooted NNI: expose its central edge, and interchange two of its
four rooted components. RootEq removes any choice of encoding/root. -/
def NNIStep (t u : Tree A) : Prop :=
  ∃ a b c e : Tree A,
    RootEq t (.fork (.fork a b) (.fork c e)) ∧
    RootEq u (.fork (.fork a c) (.fork b e))

inductive Walk : ℕ → Tree A → Tree A → Prop
  | zero (t : Tree A) : Walk 0 t t
  | succ {n : ℕ} {t u v : Tree A} : Walk n t u → NNIStep u v → Walk (n+1) t v

def Within (k : ℕ) (t u : Tree A) : Prop := ∃ n ≤ k, Walk n t u

/-- copies t n contains n+1 copies, joined by a binary duplication spine. -/
def copies (t : Tree A) : ℕ → Tree A
  | 0 => t
  | n+1 => .fork t (copies t n)

def nniBound (s : ℕ) : ℕ := 3 * (2*s-1)
def errorBudget (p k s : ℕ) : ℕ := p*k*nniBound s
def repetitions (p k s : ℕ) : ℕ := errorBudget p k s + 2
def offset (p k s : ℕ) : ℕ := p*(errorBudget p k s+1)

def amplified {p : ℕ} (F : Fin p → Tree A) (k s : ℕ) (i : Fin p) : Tree A :=
  copies (F i) (errorBudget p k s + 1)

def Corrects {p : ℕ} (k : ℕ) (F U : Fin p → Tree A) : Prop :=
  ∀ i, Within k (F i) (U i)

noncomputable def rootedTotal {p : ℕ} (addr : A → Path) (F : Fin p → Tree A) : ℝ :=
  ∑ i, cost 1 1 addr (F i)

def rootedScore {p : ℕ} (addr : A → Path) (F : Fin p → Tree A) : ℤ :=
  ∑ i, unitCost addr (F i)

noncomputable def unrootedTotal {p : ℕ} (addr : A → Path) (F : Fin p → Tree A) : ℝ :=
  ∑ i, bestRoot 1 1 addr (F i)

end FixedRadiusHardness
