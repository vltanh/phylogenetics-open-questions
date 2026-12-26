import LocusColor.Main

namespace LocusColorChallenge

universe u v w

-- BEGIN SHARED DEFINITIONS
def Rainbow {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (c : V → C) (e : E) : Prop :=
  ∀ a, ∃ x, I e x ∧ c x = a

def NoRainbow {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (c : V → C) : Prop :=
  ∀ e, ¬ Rainbow I c e

def Feasible {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (L : V → C → Prop) : Prop :=
  ∃ c : V → C, Function.Surjective c ∧ (∀ x, L x (c x)) ∧ NoRainbow I c

def Palette {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C)
    (x : V) (a : C) : Prop :=
  L x a ∧ ∀ e, I e x → a ≠ m e

noncomputable def AllowedVertices {V : Type u} {E : Type v} {C : Type w}
    [Fintype V] (I : E → V → Prop) (L : V → C → Prop) (m : E → C)
    (a : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => Palette I L m x a)

def CandidatePass {V : Type u} {E : Type v} {C : Type w}
    [Fintype V] [DecidableEq V]
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C) : Prop :=
  (∀ x, ∃ a, Palette I L m x a) ∧
    ∀ S : Finset C, S.card ≤ (S.biUnion (AllowedVertices I L m)).card

def Decisive {V : Type u} {E : Type v}
    (I : E → V → Prop) : Prop :=
  ∀ c : V → Fin 4, Function.Surjective c → ∃ e, Rainbow I c e

def WorkBound (n k q : ℕ) : ℕ :=
  q ^ k * (q * (n * k + n) + q ^ 2 * n + 1)
-- END SHARED DEFINITIONS

variable {V : Type u} {E : Type v} {C : Type w}

theorem noRainbow_iff_missing (I : E → V → Prop) (c : V → C) :
    NoRainbow I c ↔ ∃ m : E → C, ∀ e x, I e x → c x ≠ m e := by
  exact LocusColor.noRainbow_iff_missing I c

theorem surjective_palette_iff (A : V → C → Prop) :
    (∃ c : V → C, Function.Surjective c ∧ ∀ x, A x (c x)) ↔
      (∀ x, ∃ a, A x a) ∧
        ∃ r : C → V, Function.Injective r ∧ ∀ a, A (r a) a := by
  exact LocusColor.surjective_palette_iff A

theorem feasible_iff_candidate [Fintype V] [DecidableEq V] [Finite C]
    (I : E → V → Prop) (L : V → C → Prop) :
    Feasible I L ↔ ∃ m : E → C, CandidatePass I L m := by
  exact LocusColor.feasible_iff_candidate I L

theorem candidate_failure_iff [Fintype V] [DecidableEq V]
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C) :
    ¬ CandidatePass I L m ↔
      (∃ x, ∀ a, ¬ Palette I L m x a) ∨
        ∃ S : Finset C, (S.biUnion (AllowedVertices I L m)).card < S.card := by
  exact LocusColor.candidate_failure_iff I L m

theorem decisive_iff_all_fail [Fintype V] [DecidableEq V]
    (I : E → V → Prop) :
    Decisive I ↔ ∀ m : E → Fin 4,
      ¬ CandidatePass I (fun (_ : V) (_ : Fin 4) => True) m := by
  exact LocusColor.decisive_iff_all_fail I

open scoped Classical in
theorem missing_map_count [Fintype E] [Fintype C] :
    Fintype.card (E → C) = Fintype.card C ^ Fintype.card E := by
  exact LocusColor.missing_map_count (E := E) (C := C)

theorem hall_subset_count [Fintype C] :
    Fintype.card (Finset C) = 2 ^ Fintype.card C := by
  exact LocusColor.hall_subset_count (C := C)

theorem four_color_work_bound (n k : ℕ) :
    WorkBound n k 4 = 4 ^ k * (4 * n * k + 20 * n + 1) := by
  exact LocusColor.four_color_work_bound n k

end LocusColorChallenge
