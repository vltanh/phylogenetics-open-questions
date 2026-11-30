import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

set_option linter.unusedSectionVars false

namespace ExpectedSubtrees

variable {K Ω : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite list of weighted outcomes; repeated outcomes are allowed. -/
abbrev Atoms (K Ω : Type) := List (K × Ω)

/-- The mass of an event, without a positivity or normalization assumption. -/
def mass (xs : Atoms K Ω) (P : Ω → Prop) : K :=
  match xs with
  | [] => 0
  | (w, x) :: rest => (if P x then w else 0) + mass rest P

def Nonnegative (xs : Atoms K Ω) : Prop := ∀ a ∈ xs, 0 ≤ a.1

def Probability (xs : Atoms K Ω) : Prop := Nonnegative xs ∧ mass xs (fun _ => True) = 1

def AlmostSure (xs : Atoms K Ω) (P : Ω → Prop) : Prop :=
  ∀ a ∈ xs, 0 < a.1 → P a.2

@[simp] theorem mass_nil (P : Ω → Prop) : mass ([] : Atoms K Ω) P = 0 := rfl
@[simp] theorem mass_cons (w : K) (x : Ω) (xs : Atoms K Ω) (P : Ω → Prop) :
    mass ((w,x)::xs) P = (if P x then w else 0) + mass xs P := rfl
@[simp] theorem mass_false (xs : Atoms K Ω) : mass xs (fun _ => False) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [mass, ih]

theorem nonnegative_tail {a : K × Ω} {xs : Atoms K Ω}
    (h : Nonnegative (a :: xs)) : Nonnegative xs := by
  intro b hb
  exact h b (List.mem_cons_of_mem a hb)

theorem mass_nonneg (xs : Atoms K Ω) (h : Nonnegative xs) (P : Ω → Prop) :
    0 ≤ mass xs P := by
  induction xs with
  | nil => exact le_refl _
  | cons a xs ih =>
    rw [mass_cons]
    apply add_nonneg
    · split
      · exact h a (by simp)
      · exact le_refl _
    · exact ih (nonnegative_tail h)

theorem mass_congr (xs : Atoms K Ω) {P Q : Ω → Prop}
    (h : ∀ a ∈ xs, P a.2 ↔ Q a.2) : mass xs P = mass xs Q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass_cons, mass_cons, h a (by simp), ih]
    intro b hb
    exact h b (by simp [hb])

theorem mass_congr_ae (xs : Atoms K Ω) (h : Nonnegative xs) {P Q : Ω → Prop}
    (he : AlmostSure xs (fun x => P x ↔ Q x)) : mass xs P = mass xs Q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass_cons, mass_cons]
    have ha := h a (by simp)
    have ht : Nonnegative xs := nonnegative_tail h
    have het : AlmostSure xs (fun x => P x ↔ Q x) := by
      intro b hb hw
      exact he b (by simp [hb]) hw
    rw [ih ht het]
    by_cases hw : 0 < a.1
    · rw [show P a.2 ↔ Q a.2 from he a (by simp) hw]
    · have hz : a.1 = 0 := le_antisymm (le_of_not_gt hw) ha
      simp [hz]

theorem mass_compl (xs : Atoms K Ω) (P : Ω → Prop) :
    mass xs (fun x => ¬ P x) = mass xs (fun _ => True) - mass xs P := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass, ih, ite_true]
    by_cases h : P a.2 <;> simp [h] <;> ring1

theorem mass_and_compl (xs : Atoms K Ω) (P Q : Ω → Prop) :
    mass xs (fun x => P x ∧ ¬ Q x) = mass xs P - mass xs (fun x => P x ∧ Q x) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass, ih]
    by_cases hp : P a.2 <;> by_cases hq : Q a.2 <;> simp [hp,hq] <;> ring1

theorem mass_zero_iff (xs : Atoms K Ω) (h : Nonnegative xs) (P : Ω → Prop) :
    mass xs P = 0 ↔ AlmostSure xs (fun x => ¬ P x) := by
  induction xs with
  | nil => simp [mass, AlmostSure]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : Nonnegative xs := nonnegative_tail h
    constructor
    · intro he
      have hm := mass_nonneg xs ht P
      intro b hb hw
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        intro hp
        simp only [mass, hp, ite_true] at he
        linarith
      · have hz : mass xs P = 0 := by
          simp only [mass] at he
          split at he
          · linarith
          · linarith
        exact (ih ht).mp hz b hb hw
    · intro he
      have hn : P a.2 → a.1 = 0 := by
        intro hp
        by_contra hz
        have hw : 0 < a.1 := lt_of_le_of_ne ha (Ne.symm hz)
        exact he a (by simp) hw hp
      have he' : AlmostSure xs (fun x => ¬ P x) := by
        intro b hb hw
        exact he b (by simp [hb]) hw
      rw [mass_cons, (ih ht).mpr he']
      by_cases hp : P a.2 <;> simp [hp, hn]

theorem mass_one_iff (xs : Atoms K Ω) (h : Probability xs) (P : Ω → Prop) :
    mass xs P = 1 ↔ AlmostSure xs P := by
  have hc := mass_compl xs P
  rw [h.2] at hc
  have hz := mass_zero_iff xs h.1 (fun x => ¬ P x)
  simp only [not_not] at hz
  constructor
  · intro hp
    apply hz.mp
    rw [hc, hp, sub_self]
  · intro hp
    have := hz.mpr hp
    rw [hc] at this
    linarith

theorem mass_sub_event (xs : Atoms K Ω) (h : Nonnegative xs) (P Q : Ω → Prop)
    (hsub : AlmostSure xs (fun x => Q x → P x)) :
    mass xs (fun x => P x ∧ ¬ Q x) = mass xs P - mass xs Q := by
  rw [mass_and_compl]
  congr 1
  apply mass_congr_ae xs h
  intro a ha hw
  exact ⟨And.right, fun hq => ⟨hsub a ha hw hq,hq⟩⟩

theorem event_inclusion_of_equal_mass (xs : Atoms K Ω) (h : Nonnegative xs)
    (P Q : Ω → Prop) (he : mass xs (fun x => P x ∧ Q x) = mass xs P) :
    AlmostSure xs (fun x => P x → Q x) := by
  have hz : mass xs (fun x => P x ∧ ¬ Q x) = 0 := by
    rw [mass_and_compl, he, sub_self]
  have hn := (mass_zero_iff xs h _).mp hz
  intro a ha hw hp
  by_contra hq
  exact hn a ha hw ⟨hp,hq⟩

theorem mass_union (xs : Atoms K Ω) (P Q : Ω → Prop) :
    mass xs (fun x => P x ∨ Q x) =
      mass xs P + mass xs Q - mass xs (fun x => P x ∧ Q x) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass, ih]
    by_cases hp : P a.2 <;> by_cases hq : Q a.2 <;> simp [hp,hq] <;> ring1

theorem exists_positive_event (xs : Atoms K Ω) (h : Nonnegative xs)
    (P : Ω → Prop) (hp : 0 < mass xs P) :
    ∃ a ∈ xs, 0 < a.1 ∧ P a.2 := by
  by_contra hn
  have hz : mass xs P = 0 := by
    apply (mass_zero_iff xs h P).mpr
    intro a ha hw he
    exact hn ⟨a,ha,hw,he⟩
  rw [hz] at hp
  exact (lt_irrefl _ hp)

/-- Push a finite distribution forward, retaining the weights. -/
def mapAtoms {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω) : Atoms K Ξ :=
  xs.map (fun a => (a.1, f a.2))

theorem mass_map {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω) (P : Ξ → Prop) :
    mass (mapAtoms f xs) P = mass xs (fun x => P (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if P (f a.2) then a.1 else 0) + mass (mapAtoms f xs) P =
      (if P (f a.2) then a.1 else 0) + mass xs (fun x => P (f x))
    rw [ih]

theorem probability_map {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω)
    (hp : Probability xs) : Probability (mapAtoms f xs) := by
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hp.1 b hb
  · rw [mass_map]
    exact hp.2

theorem almostSure_map {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω) (P : Ξ → Prop) :
    AlmostSure (mapAtoms f xs) P ↔ AlmostSure xs (fun x => P (f x)) := by
  constructor
  · intro h a ha hw
    exact h (a.1,f a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩) hw
  · intro h a ha hw
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h b hb hw

end
end ExpectedSubtrees
