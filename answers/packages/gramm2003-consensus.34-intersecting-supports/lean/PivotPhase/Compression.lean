module
public import PivotPhase.System
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {V : Type*}

theorem toggle (a b c d e : Bool) (h : (a ^^ b) = e) :
    ((c ^^ d) = e) ↔ (a ^^ c) = (b ^^ d) := by
  subst e
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem separator (E : V → V → Bool → Prop) (Y K : V → Prop)
    (base guess : V → Bool) (symm : ∀ u v e, E u v e → E v u e)
    (old : consistent E (fun u => ¬Y u) base)
    (trial : consistent E (fun u => K u ∧ Y u) guess) :
    (∃ c, consistent E K c ∧ ∀ u, K u → Y u → c u = guess u) ↔
    (∃ side, separates E (fun u => K u ∧ ¬Y u) side ∧
      ∀ u v e, K u → Y u → K v → ¬Y v → E u v e →
        side v = (base v ^^ (guess u ^^ e))) := by
  constructor
  · rintro ⟨c,h,g⟩
    refine ⟨fun v => base v ^^ c v,?_,?_⟩
    · intro u v e a b f
      exact (toggle _ _ _ _ _ (old _ _ _ a.2 b.2 f)).mp (h _ _ _ a.1 b.1 f)
    · intro u v e ku yu kv _ f
      have a := h u v e ku kv f
      rw [g u ku yu] at a
      rw [← a]
      simp
  · rintro ⟨s,h,g⟩
    let c (u : V) := if Y u then guess u else base u ^^ s u
    have mixed (u v : V) (e : Bool) (a : K u) (b : K v) (f : E u v e)
        (i : Y u) (j : ¬Y v) : (c u ^^ c v) = e := by
      simp [c,i,j,g u v e a i b j f]
    refine ⟨c,?_,fun u _ hu => by simp [c,hu]⟩
    intro u v e a b f
    by_cases i : Y u
    · by_cases j : Y v
      · simpa [c,i,j] using trial u v e ⟨a,i⟩ ⟨b,j⟩ f
      · exact mixed _ _ _ a b f i j
    by_cases j : Y v
    · rw [Bool.xor_comm]
      exact mixed _ _ _ b a (symm u v e f) j i
    apply (toggle _ _ _ _ _ (old u v e i j f)).mpr
    simpa [c,i,j] using h u v e ⟨a,i⟩ ⟨b,j⟩ f

theorem branch (fit : Finset V → Prop) (hered : ∀ S T, S ⊆ T → fit T → fit S)
    (U W : Finset V) (sub : W ⊆ U) (bad : ¬fit W) (k : ℕ) :
    (∃ S ⊆ U, fit S ∧ (U \ S).card ≤ k+1) ↔
    ∃ r ∈ W, ∃ S ⊆ U.erase r, fit S ∧ (U.erase r \ S).card ≤ k := by
  constructor
  · rintro ⟨S,a,h,b⟩
    have m : ¬W ⊆ S := fun u => bad (hered W S u h)
    obtain ⟨r,rw,rs⟩ := not_subset.mp m
    have ru := sub rw
    have e : U.erase r \ S = (U \ S).erase r := by ext; simp; tauto
    refine ⟨r,rw,S,?_,h,?_⟩
    · exact fun i hi => mem_erase.mpr ⟨by rintro rfl; contradiction,a hi⟩
    rw [e,card_erase_of_mem (mem_sdiff.mpr ⟨ru,rs⟩)]
    omega
  · rintro ⟨r,rw,S,a,h,b⟩
    have e : U.erase r \ S = (U \ S).erase r := by ext; simp; tauto
    rw [e,card_erase_eq_ite] at b
    exact ⟨S,a.trans (erase_subset _ _),h,by split at b <;> omega⟩

end PivotPhase
