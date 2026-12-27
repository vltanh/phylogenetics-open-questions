module

public import PathAttachment.StatementPhysical

@[expose] public section

noncomputable section

namespace PathAttachment

inductive Route (ι : Type*) where
  | source : ι → Route ι
  | pass : ℝ → Route ι → Route ι
  | mix : ℝ → Route ι → Route ι → Route ι

def Route.Valid {ι : Type*} : Route ι → Prop
  | .source _ => True
  | .pass len r => 0 < len ∧ r.Valid
  | .mix g r s => 0 < g ∧ g < 1 ∧ r.Valid ∧ s.Valid

noncomputable def Route.mass {ι : Type*} (r : Route ι) (i : ι) : ℝ := by
  classical
  exact match r with
  | .source j => if i = j then 1 else 0
  | .pass _ s => s.mass i
  | .mix g s t => g * s.mass i + (1 - g) * t.mass i

def Route.meanLength {ι : Type*} : Route ι → ℝ
  | .source _ => 0
  | .pass len r => len + r.meanLength
  | .mix g r s => g * r.meanLength + (1 - g) * s.meanLength

def Route.distance {ι : Type*} (z : ι → ℝ) (x : ℝ) : Route ι → ℝ
  | .source i => |z i - x|
  | .pass len r => len + r.distance z x
  | .mix g r s => g * r.distance z x + (1 - g) * s.distance z x

noncomputable def Route.sites {ι : Type*} : Route ι → Finset ι := by
  classical
  exact fun r => match r with
  | .source i => {i}
  | .pass _ s => s.sites
  | .mix _ s t => s.sites ∪ t.sites

inductive RankedStep {N : ℕ} (v : Fin N) where
  | source
  | pass (p : Fin N) (before : p.val < v.val) (len : ℝ)
  | mix (p q : Fin N) (beforeP : p.val < v.val) (beforeQ : q.val < v.val)
      (lenP lenQ gamma : ℝ)

def RankedStep.Valid {N : ℕ} {v : Fin N} : RankedStep v → Prop
  | .source => True
  | .pass _ _ len => 0 < len
  | .mix p q _ _ lenP lenQ gamma =>
      p ≠ q ∧ 0 < lenP ∧ 0 < lenQ ∧ 0 < gamma ∧ gamma < 1

def dagSource {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Prop :=
  match P v with
  | .source => True
  | _ => False

def dagArc {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (u v : Fin N) : Prop :=
  match P v with
  | .source => False
  | .pass p _ _ => u = p
  | .mix p q _ _ _ _ _ => u = p ∨ u = q

def dagRoute {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Route (Fin N) :=
  match P v with
  | .source => .source v
  | .pass p _ len => .pass len (dagRoute P p)
  | .mix p q _ _ lenP lenQ gamma =>
      .mix gamma (.pass lenP (dagRoute P p)) (.pass lenQ (dagRoute P q))
termination_by v.val
decreasing_by all_goals assumption

noncomputable def routeAtom {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (s : (dagRoute P v).sites) : Atom :=
  physicalAtom t (edge s.val) ((dagRoute P v).mass s.val) (z s.val)

end PathAttachment
