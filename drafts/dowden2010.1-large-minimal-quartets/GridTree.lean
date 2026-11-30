import GridSplits

namespace LargeMinimalQuartets.Grid
variable {X Y : Type}

def flip (s : Side X) : Side X := fun x => !(s x)
def singleton [DecidableEq X] (x : X) : Side X := fun y => decide (y = x)

/-- A compatible oriented split family, with both orientations and all trivial splits.
Adding the constant split is a fixed convention on every ground set. -/
structure IsTree [DecidableEq X] (T : Splits X) : Prop where
  compatible : Compatible T
  flip : ∀ s, T s → T (Grid.flip s)
  empty : T (fun _ => false)
  single : ∀ x, T (singleton x)

def pull (f : X → Y) (T : Splits Y) : Splits X := fun s =>
  ∃ t, T t ∧ ∀ x, t (f x) = s x

theorem pull_tree [DecidableEq X] [DecidableEq Y] {f : X → Y}
    (inj : ∀ x y, f x = f y → x = y) {T : Splits Y} (hT : IsTree T) :
    IsTree (pull f T) where
  compatible := by
    intro s hs t ht a b c d hsep hab hcd
    obtain ⟨u,hu,us⟩ := hs
    obtain ⟨v,hv,vt⟩ := ht
    apply hT.compatible u hu v hv (f a) (f b) (f c) (f d)
    · simpa only [Separates,us] using hsep
    · simpa only [vt] using hab
    · simpa only [vt] using hcd
  flip := by
    intro s hs
    obtain ⟨u,hu,e⟩ := hs
    exact ⟨flip u,hT.flip _ hu,fun x => by simp only [flip,e]⟩
  empty := ⟨fun _ => false, hT.empty, fun _ => rfl⟩
  single := by
    intro x
    refine ⟨singleton (f x), hT.single _, fun y => ?_⟩
    have eqs : f y = f x ↔ y = x := ⟨inj y x,congrArg f⟩
    simp only [singleton, eqs]

theorem pull_displays {T : Splits Y} {f : X → Y} {a b c d : X} :
    Displays (pull f T) a b c d ↔ Displays T (f a) (f b) (f c) (f d) := by
  constructor
  · rintro ⟨s,⟨u,hu,us⟩,hs⟩
    exact ⟨u,hu,by simpa only [Separates,us] using hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨fun x => u (f x), ⟨u,hu,fun _ => rfl⟩, hs⟩

structure Quartet (X : Type) where
  a : X
  b : X
  c : X
  d : X
  deriving DecidableEq, Repr

def Quartet.map (f : X → Y) (q : Quartet X) : Quartet Y := ⟨f q.a, f q.b, f q.c, f q.d⟩

def Shows (T : Splits X) (q : Quartet X) : Prop := Displays T q.a q.b q.c q.d

def Definitive [DecidableEq X] (Q : List (Quartet X)) (T : Splits X) : Prop :=
  IsTree T ∧ (∀ q ∈ Q, Shows T q) ∧
    ∀ U, IsTree U → (∀ q ∈ Q, Shows U q) → U = T

def Minimal [DecidableEq X] (Q : List (Quartet X)) (T : Splits X) : Prop :=
  Q.Nodup ∧ Definitive Q T ∧
  ∀ q ∈ Q, ∃ U, IsTree U ∧ ¬Shows U q ∧ ∀ r ∈ Q, r ≠ q → Shows U r

end LargeMinimalQuartets.Grid

namespace LargeMinimalQuartets.Grid

/-- The map is used only on positions 0 through last, inclusive. -/
structure Order (X : Type) where
  atPos : Nat → X
  last : Nat
  long : 2 ≤ last
  onto : ∀ x, ∃ i, i ≤ last ∧ atPos i = x
  injective : ∀ i, i ≤ last → ∀ j, j ≤ last → atPos i = atPos j → i = j

def Prefix {X : Type} (o : Order X) (k : Nat) (s : Side X) : Prop :=
  ∀ i, i ≤ o.last → s (o.atPos i) = decide (i < k)

def Caterpillar {X : Type} [DecidableEq X] (o : Order X) (T : Splits X) : Prop :=
  IsTree T ∧ ∀ k, 1 ≤ k → k ≤ o.last → ∃ s, T s ∧ Prefix o k s

def Quartet.Distinct (q : Quartet X) : Prop := [q.a,q.b,q.c,q.d].Nodup

def Realized (n m : Nat) : Prop :=
  ∃ (X : Type) (_ : DecidableEq X) (a : Order X) (Q : List (Quartet X)) (T : Splits X),
    a.last+1=n ∧ Q.length=m ∧ Minimal Q T ∧ Caterpillar a T ∧ ∀ x ∈ Q, x.Distinct

end LargeMinimalQuartets.Grid
