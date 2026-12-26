module
public import PhaseObstructions.Defs
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

@[simp] theorem mem_het : i ∈ heterozygous A r ↔ A r i = none := by
  simp [heterozygous]

theorem diag_obs {g : Bool × Bool} (hi : A r i = none) (hj : A r j = none) :
    observed A P r i j g ↔ (P r i ^^ P r j) = (g.1 ^^ g.2) := by
  rcases g with ⟨a,b⟩
  simp only [observed, allele, hi, hj, Option.getD_none, Bool.exists_bool]
  cases P r i <;> cases P r j <;> cases a <;> cases b <;> decide

theorem static_obs {g : Bool × Bool} (h : A r i ≠ none ∨ A r j ≠ none) :
    observed A P r i j g → observed A Q r i j g := by
  rintro ⟨b,rfl⟩
  unfold observed allele
  cases hi : A r i <;> cases hj : A r j
  · simp [hi,hj] at h
  · refine ⟨(Q r i ^^ P r i) ^^ b, ?_⟩
    cases Q r i <;> cases P r i <;> cases b <;> rfl
  · refine ⟨(Q r j ^^ P r j) ^^ b, ?_⟩
    cases Q r j <;> cases P r j <;> cases b <;> rfl
  · exact ⟨b,rfl⟩

theorem as_prescribed {g : Bool × Bool}
    (h : wide A r ∨ (A r i).isSome = true ∨ (A r j).isSome = true)
    (hr : r ∈ U) (hq : respects A U P Q) :
    observed A P r i j g → observed A Q r i j g := by
  by_cases h' : A r i ≠ none ∨ A r j ≠ none
  · exact static_obs h'
  push Not at h'
  rw [diag_obs h'.1 h'.2, diag_obs h'.1 h'.2]
  have hw : wide A r := by simpa [h'.1,h'.2] using h
  rw [hq r hr hw i (mem_het.mpr h'.1), hq r hr hw j (mem_het.mpr h'.2)]
  exact id

theorem narrow_eq (hn : ¬wide A r) (hi : A r i = none) (hj : A r j = none) (hij : i < j) :
    heterozygous A r = {i,j} := by
  have hh : ({i,j} : Finset _) ⊆ heterozygous A r := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> simp [*]
  apply (eq_of_subset_of_card_le hh _).symm
  rw [card_pair hij.ne]
  exact Nat.le_of_not_lt hn

theorem pair_unique {a b : Fin m} (hab : a < b) (hij : i < j)
    (h : ({a,b} : Finset _) = {i,j}) : a = i ∧ b = j := by
  have ha : a ∈ ({i,j} : Finset _) := h ▸ (by simp : a ∈ ({a,b} : Finset _))
  have hb : b ∈ ({i,j} : Finset _) := h ▸ (by simp : b ∈ ({a,b} : Finset _))
  simp at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst_vars <;>
    first | exact ⟨rfl,rfl⟩ | exfalso; omega

theorem forced_criterion (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m) :
    clean rooted A U P ↔ ∃ Q, respects A U P Q ∧ fitsPhase rooted A U Q := by
  constructor
  · intro hc
    unfold clean at hc
    choose! miss hm using hc
    let Q : Phase R m := fun r j => if wide A r then P r j else
      decide (∃ i, i < j ∧ heterozygous A r = {i,j} ∧
          (miss i j).1 = (miss i j).2)
    have hr : respects A U P Q := fun r _ hw j _ => by simp [Q,hw]
    have hs : respects A U Q P := fun r h hw j hj => (hr r h hw j hj).symm
    refine ⟨Q,hr,fun i j hij => ⟨miss i j, ?_⟩⟩
    rintro (ha|⟨r,hu,ho⟩)
    · exact hm i j hij (.inl ha)
    by_cases h : wide A r ∨ (A r i).isSome = true ∨ (A r j).isSome = true
    · exact hm i j hij (.inr ⟨r,hu,h,as_prescribed h hu hs ho⟩)
    simp only [not_or, Option.isSome_iff_ne_none, not_not] at h
    have he := narrow_eq h.1 h.2.1 h.2.2 hij
    have qi : Q r i = false := by
      simp only [Q,ite_eq_right h.1,decide_eq_false_iff_not]
      rintro ⟨a,ha,he',_⟩
      exact hij.ne (pair_unique ha hij (he'.symm.trans he)).2
    have qj : Q r j = decide ((miss i j).1 = (miss i j).2) := by
      simp only [Q,ite_eq_right h.1]
      congr 1
      apply propext
      exact ⟨fun ⟨a,ha,he',hg⟩ => (pair_unique ha hij (he'.symm.trans he)).1 ▸ hg,
        fun hg => ⟨i,hij,he,hg⟩⟩
    rw [diag_obs h.2.1 h.2.2, qi, qj] at ho
    cases h₁ : (miss i j).1 <;> cases h₂ : (miss i j).2 <;> simp [h₁,h₂] at ho
  · rintro ⟨Q,hr,hf⟩ i j hij
    obtain ⟨g,hg⟩ := hf i j hij
    refine ⟨g,?_⟩
    rintro (ha|⟨r,hu,h,ho⟩)
    · exact hg (.inl ha)
    exact hg (.inr ⟨r,hu,as_prescribed h hu hr ho⟩)

end PhaseObstructions
