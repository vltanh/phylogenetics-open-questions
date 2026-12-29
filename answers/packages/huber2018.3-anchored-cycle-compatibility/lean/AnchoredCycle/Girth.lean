module

public import AnchoredCycle.GirthDefs
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {d : ℕ}

def pool : ℕ → Finset (List Color)
  | 0 => {[]}
  | k + 1 => insert [] (univ.biUnion fun c : Color => (pool k).image (List.cons c))

theorem pool_contains {w : List Color} (h : w.length ≤ d) : w ∈ pool d := by
  induction d generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [pool, hw]
  | succ d ih =>
    cases w with
    | nil => simp [pool]
    | cons i w =>
      rw [pool]
      refine mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨w, ih ?_, rfl⟩⟩)
      simpa using h

theorem finite_ball (d : ℕ) : Finite (Ball d) :=
  Finite.of_injective (fun x : Ball d => (⟨x.val, pool_contains x.property.2⟩ : ↥(pool d)))
    (by intro x y h; exact Subtype.ext (congrArg (fun z : ↥(pool d) => z.val) h))

theorem flip_valid (i : Color) (x : Ball d) :
    Clean (Flip d i x) ∧ (Flip d i x).length ≤ d := by
  obtain ⟨w, hw, hl⟩ := x
  simp only [Flip]
  split
  · cases w with
    | nil => simp [Clean]
    | cons j w =>
      exact ⟨(show _ ∧ _ from hw).2, by simp only [List.length_cons] at hl; simp; omega⟩
  · split
    · exact ⟨⟨by assumption, hw⟩, by simp; omega⟩
    · exact ⟨hw, hl⟩

def flip (i : Color) (x : Ball d) : Ball d := ⟨Flip d i x, flip_valid i x⟩

theorem flip_involutive (i : Color) : Function.Involutive (flip (d := d) i) := by
  rintro ⟨w, hw, hl⟩
  apply Subtype.ext
  change Flip d i (Flip d i w) = w
  by_cases he : w.head? = some i
  · cases w with
    | nil => simp at he
    | cons j w =>
      have hij : j = i := by simpa using he
      subst j
      rw [Clean] at hw
      have h : w.length < d := by simp only [List.length_cons] at hl; omega
      simp [Flip, hw.1, h]
  · by_cases h : w.length < d <;> simp [Flip, he, h]

def step (i : Color) (e : Equiv.Perm (Ball d)) :=
  (Function.Involutive.toPerm _ (flip_involutive i)).trans e

theorem step_involutive (i : Color) : Function.Involutive (step (d := d) i) := by
  intro p
  ext x : 1
  exact congrArg p (flip_involutive i x)

def emptyWord (d : ℕ) : Ball d := ⟨[], by simp [Clean]⟩

theorem trace_word {w : List Color} (hc : Clean w) (hl : w.length ≤ d)
    (e : Equiv.Perm (Ball d)) :
    walk step e w (emptyWord d) = e ⟨w, hc, hl⟩ := by
  induction w generalizing e with
  | nil => rfl
  | cons i w ih =>
    rw [Clean] at hc
    have hw : w.length < d := by simp only [List.length_cons] at hl; omega
    rw [walk, ih hc.2 hw.le]
    apply congrArg e
    apply Subtype.ext
    change Flip d i w = _
    simp [Flip, hc.1, hw]

theorem step_safe (d : ℕ) : Safe d (step (d := d)) := by
  refine ⟨step_involutive, ?_⟩
  intro e w hn hc hl he
  have h := trace_word hc hl e
  rw [he] at h
  exact hn (congrArg Subtype.val (e.injective h.symm))

theorem finite_safe (d : ℕ) :
    ∃ (A : Type) (_ : Fintype A), Nonempty A ∧ ∃ s : Color → A → A, Safe d s := by
  classical
  let _ := finite_ball d
  let _ := Fintype.ofFinite (Ball d)
  exact ⟨Equiv.Perm (Ball d), inferInstance, ⟨Equiv.refl _⟩, step, step_safe d⟩

/-- `lem:girth` Finite involutions have no short reduced closed walk. -/
theorem numbered_safe (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Color → Fin n → Fin n, Safe d s := by
  obtain ⟨A, inst, hn, t, ht⟩ := finite_safe d
  let e := Fintype.equivFin A
  let s := fun i x => e (t i (e.symm x))
  have hw (x : Fin (Fintype.card A)) (w : List Color) :
      e.symm (walk s x w) = walk t (e.symm x) w := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      rw [walk, ih, walk]
      simp [s]
  refine ⟨Fintype.card A,Fintype.card_pos_iff.mpr hn,s,?_,?_⟩
  · intro i x
    simp [s,ht.1 i _]
  · intro x w hn hc hl he
    apply ht.2 (e.symm x) w hn hc hl
    rw [← hw,he]

end AnchoredCycle.Sparse
