import Mathlib

set_option autoImplicit false

namespace ChainedWindows

abbrev Interval := ℕ × ℕ
abbrev Word := List ℕ
abbrev Matrix := ℕ → ℕ → ℚ
abbrev Table := Interval → Finset Word

def left (v : Interval) : Interval := (v.1, v.2 / 2)
def right (v : Interval) : Interval := (v.1 + v.2 / 2, v.2 - v.2 / 2)

inductive Reaches : Interval → Interval → Prop
  | refl (v : Interval) : Reaches v v
  | left {v w : Interval} (h : 1 < v.2) (hw : Reaches (left v) w) : Reaches v w
  | right {v w : Interval} (h : 1 < v.2) (hw : Reaches (right v) w) : Reaches v w

def descendants (j h : ℕ) : Finset Interval :=
  if hh : 1 < h then
    insert (j,h) (descendants j (h/2) ∪ descendants (j+h/2) (h-h/2))
  else {(j,h)}
termination_by h
decreasing_by all_goals omega

def nodes (roots : List Interval) : Finset Interval :=
  roots.toFinset.biUnion fun r => descendants r.1 r.2

noncomputable def contexts (roots : List Interval) (rootDemand : Interval → ℚ)
    (v : Interval) : List ℚ := by
  classical
  exact (roots.filter fun r => Reaches r v).map rootDemand

def foldMin (seed : ℚ) (xs : List ℚ) : ℚ := xs.foldr min seed

def minimum : List ℚ → ℚ
  | [] => 0
  | a :: xs => foldMin a xs

noncomputable def demand (roots : List Interval) (rootDemand : Interval → ℚ)
    (v : Interval) : ℚ := minimum (contexts roots rootDemand v)

def words (sigma : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | h+1 => (Finset.range sigma).biUnion fun a =>
      (words sigma h).image (List.cons a)

def score (P : Matrix) (j : ℕ) : Word → ℚ
  | [] => 1
  | a :: w => P j a * score P (j+1) w

def mass (maxima : ℕ → ℚ) (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | h+1 => maxima j * mass maxima (j+1) h

def Normalized (P : Matrix) : Prop := ∀ j a, 0 ≤ P j a ∧ P j a ≤ 1

def select (P : Matrix) (v : Interval) (t : ℚ) (s : Finset Word) : Finset Word :=
  s.filter fun w => t < score P v.1 w

def target (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ) (v : Interval) : Finset Word :=
  select P v (tau v) (words sigma v.2)

def join (s t : Finset Word) : Finset Word :=
  s.biUnion fun u => t.image (fun v => u ++ v)

def step (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ)
    (cache : Table) (v : Interval) : Finset Word :=
  if v.2 = 1 then target P sigma tau v
  else select P v (tau v) (join (cache (left v)) (cache (right v)))

def fill (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ)
    (N : Finset Interval) : ℕ → Table
  | 0 => fun _ => ∅
  | h+1 => fun v =>
      if v ∈ N ∧ v.2 = h+1 then step P sigma tau (fill P sigma tau N h) v
      else fill P sigma tau N h v

def SplitClosed (N : Finset Interval) : Prop :=
  ∀ v ∈ N, 1 < v.2 → left v ∈ N ∧ right v ∈ N

def Coherent (tau : Interval → ℚ) (N : Finset Interval) : Prop :=
  ∀ v ∈ N, 1 < v.2 → tau (left v) ≤ tau v ∧ tau (right v) ≤ tau v


noncomputable def parents (roots : List Interval) (v : Interval) : Finset Interval := by
  classical
  exact (nodes roots).filter fun p => 1 < p.2 ∧ (v = left p ∨ v = right p)

noncomputable def downFill (roots : List Interval) (rootDemand : Interval → ℚ)
    (k : ℕ) : ℕ → (Interval → ℚ)
  | 0 => fun v => if v.2 = k then rootDemand v else 0
  | n+1 => fun v =>
      if v ∈ nodes roots ∧ v.2 + (n+1) = k then
        minimum ((parents roots v).toList.map (downFill roots rootDemand k n))
      else downFill roots rootDemand k n v


def ladder (k : ℕ) : List ℕ :=
  if hk : 1 < k then k :: ladder ((k+1)/2) else [k]
termination_by k
decreasing_by omega

def spectrumOf : List ℕ → Finset ℕ
  | [] => ∅
  | a :: xs => insert a (insert (a-1) (spectrumOf xs))

def spectrum (k : ℕ) : Finset ℕ := spectrumOf (ladder k)

inductive RawCall (M : ℕ → ℚ) (W : Interval) (eps : ℚ) : Interval → ℚ → Prop
  | root : RawCall M W eps W eps
  | left {v : Interval} {t : ℚ} (ht : RawCall M W eps v t) (hv : 1 < v.2) :
      RawCall M W eps (left v) (t / mass M (right v).1 (right v).2)
  | right {v : Interval} {t : ℚ} (ht : RawCall M W eps v t) (hv : 1 < v.2) :
      RawCall M W eps (right v) (t / mass M (left v).1 (left v).2)

end ChainedWindows
