module

public import CoopVerify.ProfileDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {M : Type} {w w' : M → List Bits}

lemma idle_allowed (a : Bits) : allowed a idle := by simp [allowed,idle]

lemma idle_advance (s : Bits) : advance s idle = s := by simp [advance,idle]

lemma effort_step (e : Bits) (w : List Bits) :
    effort (e :: w) = e.1.toNat + e.2.toNat + effort w := rfl

lemma active_length (w : List Bits) : (active w).length ≤ effort w := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    cases a <;> cases b <;> simp [active,idle,effort_step] at * <;> omega

lemma at_start (s : Bits) (w : List Bits) : s ∈ visits s w := by
  cases w <;> simp [visits]

lemma active_preserves (w : List Bits) (s : Bits) :
    effort (active w) = effort w ∧ finish s (active w) = finish s w ∧
      visits s (active w) = visits s w := by
  induction w generalizing s with
  | nil => simp [active]
  | cons e w ih =>
    by_cases z : e = idle
    · subst e
      have q : active (idle :: w) = active w := by simp [active]
      rw [q,effort_step,finish,visits,idle_advance,(ih s).1,(ih s).2.1,(ih s).2.2]
      simp [idle,insert_eq_of_mem (at_start s w)]
    have q : active (e :: w) = e :: active w := by simp [active,z]
    have p := ih (advance s e)
    simp only [q,effort_step,p.1,finish,p.2.1,visits,p.2.2,and_self]

lemma reading_active (s : Bits) (w : List Bits) :
    readBits s (active w) = readBits s w := by
  obtain ⟨a,b,c⟩ := active_preserves w s
  simp [readBits,a,b,c]

lemma profile_step (a : Bits) (l es : List Bits) :
    es ∈ profile (a :: l) ↔ es ∈ profile l ∨
     ∃ e ys, allowed a e ∧ e ≠ idle ∧ ys ∈ profile l ∧ effort (e :: ys) ≤ 2 ∧ e :: ys = es := by
  constructor
  · rintro ⟨x,h,b,rfl⟩
    cases h with
    | @cons _ y _ t ok g =>
      rw [effort_step] at b
      by_cases z : y = idle
      · subst y
        exact Or.inl ⟨_,g,by omega,by simp [active]⟩
      right
      refine ⟨y,active t,ok,z,⟨_,g,by omega,rfl⟩,?_,?_⟩
      · rw [effort_step,(active_preserves t idle).1]
        exact b
      simp [active,z]
  rintro (⟨y,h,b,rfl⟩|⟨e,_,ok,z,⟨y,h,b,rfl⟩,c,rfl⟩)
  · exact ⟨_,.cons (idle_allowed a) h,by simpa [effort_step,idle] using b,
      by simp [active]⟩
  rw [effort_step,(active_preserves y idle).1] at c
  exact ⟨_,.cons ok h,c,by simp [active,z]⟩

lemma transfer (eq : ∀ j, profile (w j) = profile (w' j))
    (join extend : (M → Reading) → Prop) (good : Panel w join extend) :
    Panel w' join extend := by
  intro s ys legal small
  have member (j : M) : active (ys j) ∈ profile (w j) := by
    rw [eq j]
    exact ⟨_,legal j,small j,rfl⟩
  unfold profile at member
  simp only [Set.mem_ofPred_eq] at member
  choose xs m b k using member
  have result := good s xs m b
  have eqs : (fun j => readBits (s j) (xs j)) = (fun j => readBits (s j) (ys j)) := by
    funext j
    rw [← reading_active _ (xs j),k j,reading_active]
  change join (fun j => readBits (s j) (xs j)) → extend (fun j => readBits (s j) (xs j)) at result
  rw [eqs] at result
  exact result

end
end CoopVerify
