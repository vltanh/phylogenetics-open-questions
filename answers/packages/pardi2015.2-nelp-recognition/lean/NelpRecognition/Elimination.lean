module

public import NelpRecognition.Inference

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {A T : Type}

theorem requirements_iff (W : Patterns A T) (S : Finset T) (s : A → Bool) :
    holds (requirements W S) s ↔ exactImage W S s := by
  constructor
  · intro h t
    constructor
    · rintro ⟨p, hp, hs⟩
      by_contra ht
      obtain ⟨a, ha, he⟩ := h {z | z.1 ∈ p ∧ z.2 = false}
        (Or.inr ⟨p, t, hp, ht, rfl⟩)
      exact Bool.noConfusion ((hs a ha).symm.trans he)
    · intro ht
      by_contra bad
      have b : blocks W t {a | s a ≠ true} := by
        intro p hp
        by_contra h'
        apply bad
        refine ⟨p,hp,?_⟩
        intro a ha
        exact by_contra fun hn => h' ⟨a,ha,hn⟩
      obtain ⟨_,hn,he⟩ := h _ (Or.inl ⟨t,ht,_,b,rfl⟩)
      exact hn he
  · rintro h c (⟨t,ht,B,b,rfl⟩|⟨p,t,hp,ht,rfl⟩)
    · obtain ⟨p,hp,hs⟩ := (h t).mpr ht
      obtain ⟨a,ha,hm⟩ := b p hp
      exact ⟨a,hm,hs a ha⟩
    · by_contra bad
      apply ht
      apply (h t).mp
      refine ⟨p,hp,?_⟩
      intro a ha
      cases e : s a
      · exact False.elim (bad ⟨a,ha,e⟩)
      · rfl

theorem forget_iff (a : A) (F : Formula A) (s : A → Bool) :
    holds (forget a F) s ↔ ∃ b : Bool, holds F (update s a b) := by
  constructor
  · intro h
    by_cases low : holds F (update s a false)
    · exact ⟨false,low⟩
    refine ⟨true, ?_⟩
    unfold holds at low
    push Not at low
    obtain ⟨c,hc,bc⟩ := low
    intro d hd
    by_contra bad
    have bd (x) : (x,update s a true x) ∉ d := fun hx => bad ⟨x,hx⟩
    have cf : (a,false) ∉ c := by simpa using bc a
    have dt : (a,true) ∉ d := by simpa using bd a
    obtain ⟨x,hx,p⟩ := h _ ⟨c,hc,cf,d,hd,dt,rfl⟩
    change x ≠ a at hx
    rcases p with h'|h'
    · exact bc x (by simpa only [update_of_ne hx] using h')
    · exact bd x (by simpa only [update_of_ne hx] using h')
  · rintro ⟨b,h⟩ r ⟨c,hc,cf,d,hd,dt,rfl⟩
    cases b
    · obtain ⟨x,p⟩ := h c hc
      have hx : x ≠ a := by
        rintro rfl
        exact cf (by simpa using p)
      exact ⟨x,hx,Or.inl (by simpa only [update_of_ne hx] using p)⟩
    · obtain ⟨x,p⟩ := h d hd
      have hx : x ≠ a := by
        rintro rfl
        exact dt (by simpa using p)
      exact ⟨x,hx,Or.inr (by simpa only [update_of_ne hx] using p)⟩

theorem project_iff (xs : List A) (F : Formula A) (s : A → Bool) :
    holds (project xs F) s ↔ ∃ t, outside xs s t ∧ holds F t := by
  induction xs generalizing F with
  | nil =>
    constructor
    · exact fun h => ⟨s,fun _ _ => rfl,h⟩
    · rintro ⟨t,h,ht⟩
      have eq : s = t := funext fun a => h a List.not_mem_nil
      subst t
      exact ht
  | cons a xs ih =>
    rw [project, ih]
    constructor
    · rintro ⟨t,hs,h⟩
      obtain ⟨b,hb⟩ := (forget_iff a F t).mp h
      refine ⟨_,?_,hb⟩
      intro x hx
      simp only [List.mem_cons,not_or] at hx
      rw [update_of_ne hx.1]
      exact hs x hx.2
    · rintro ⟨t,hs,h⟩
      refine ⟨update t a (s a),?_,(forget_iff ..).mpr ⟨t a,?_⟩⟩
      · intro x hx
        by_cases e : x = a
        · simp [e]
        · rw [update_of_ne e]
          exact hs x (by simp [e,hx])
      · simpa using h

theorem realizable (W : Patterns A T) (S : Finset T) (xs : List A) (all : ∀ a, a ∈ xs) :
    holds (project xs (requirements W S)) (fun _ => false) ↔ ∃ s, exactImage W S s := by
  rw [project_iff]
  exact ⟨fun ⟨t,_,ht⟩ => ⟨t,(requirements_iff ..).mp ht⟩,
    fun ⟨t,ht⟩ => ⟨t,fun a ha => (ha (all a)).elim,(requirements_iff ..).mpr ht⟩⟩

end NelpRecognition
