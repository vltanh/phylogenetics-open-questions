module

public import NelpRecognition.Elimination

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {A T : Type}

private theorem set_head (a : A) (xs : List A) (s t : A → Bool)
    (h : outside (a :: xs) s t) : outside xs (update s a (t a)) t := by
  intro x hx
  by_cases e : x = a
  · simp [e]
  · rw [update_of_ne e]
    exact h x (by simp [e,hx])

theorem recover_correct (F : Formula A) (xs : List A) (unique : xs.Nodup) (s : A → Bool)
    (h : holds (project xs F) s) :
    outside xs s (recover F xs s) ∧ holds F (recover F xs s) ∧
      ∀ t, outside xs s t → holds F t → before (recover F xs s) t xs := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ _ => rfl,h,fun _ _ _ => trivial⟩
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have step (b : Bool) (feas : holds (project xs F) (update s a b))
        (best : b = true → ∀ t, outside (a :: xs) s t → holds F t → t a = true) :
        outside (a :: xs) s (recover F xs (update s a b)) ∧
        holds F (recover F xs (update s a b)) ∧
        ∀ t, outside (a :: xs) s t → holds F t →
          before (recover F xs (update s a b)) t (a :: xs) := by
      obtain ⟨same,ok,first⟩ := ih rest _ feas
      have eq : recover F xs (update s a b) a = b := by
        rw [← same a fresh,update_self]
      refine ⟨?_,ok,?_⟩
      · intro x hx
        simp only [List.mem_cons,not_or] at hx
        rw [← same x hx.2,update_of_ne hx.1]
      · intro t ht good
        rw [before,eq]
        refine ⟨fun hb => best hb t ht good,fun he => first t ?_ good⟩
        rw [he]
        exact set_head a xs s t ht
    rw [recover]
    split
    · exact step false (by assumption) (by simp)
    · rename_i high
      have forced (t : A → Bool) (ht : outside (a :: xs) s t) (ok : holds F t) :
          t a = true := by
        have p := (project_iff xs F _).mpr ⟨t,set_head a xs s t ht,ok⟩
        cases e : t a with
        | true => rfl
        | false => rw [e] at p; exact (high p).elim
      obtain ⟨t,ht,ok⟩ := (project_iff ..).mp h
      refine step true ?_ (fun _ => forced)
      rw [← forced t ht ok]
      exact (project_iff ..).mpr ⟨t,set_head a xs s t ht,ok⟩

theorem chosen (W : Patterns A T) (S : Finset T) (xs : List A)
    (unique : xs.Nodup) (all : ∀ a, a ∈ xs)
    (h : holds (project xs (requirements W S)) (fun _ => false)) :
    exactImage W S (representative W S xs) ∧
    ∀ t, exactImage W S t → before (representative W S xs) t xs := by
  obtain ⟨_,ok,first⟩ := recover_correct _ _ unique _ h
  exact ⟨(requirements_iff ..).mp ok,
    fun t ht => first t (fun a ha => (ha (all a)).elim) ((requirements_iff ..).mpr ht)⟩

private theorem same_support (s t : A → Bool) (xs : List A)
    (first : before s t xs)
    (back : ∀ a, t a = true → s a = true) :
    ∀ a ∈ xs, s a = t a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [before] at first
    have ha : s a = t a := by
      apply Bool.eq_iff_iff.mpr
      exact ⟨first.1,back a⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ha
    · exact ih (first.2 ha) x h

theorem unique_code (s t : A → Bool) (xs : List A) (all : ∀ a, a ∈ xs)
    (left : before s t xs) (right : before t s xs) : s = t := by
  have same : ∀ a ∈ xs, s a = t a := by
    clear all
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [before] at left right
      have ha : s a = t a := Bool.eq_iff_iff.mpr ⟨left.1,right.1⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ha
      · exact ih (left.2 ha) (right.2 ha.symm) x h
  exact funext fun a => same a (all a)

theorem essential (W : Patterns A T) (S : Finset T) (xs : List A)
    (unique : xs.Nodup) (all : ∀ a, a ∈ xs)
    (h : holds (project xs (requirements W S)) (fun _ => false))
    (p : T → Finset A)
    (w : ∀ t ∈ S, (p t,t) ∈ W)
    (used : ∀ t ∈ S, ∀ a ∈ p t, representative W S xs a = true) :
    ∀ a, representative W S xs a = true ↔ ∃ t ∈ S, a ∈ p t := by
  obtain ⟨ok,first⟩ := chosen W S xs unique all h
  let u (a : A) := decide (∃ t ∈ S, a ∈ p t)
  have back (a) (ha : u a = true) : representative W S xs a = true := by
    obtain ⟨t,ht,hp⟩ := of_decide_eq_true ha
    exact used t ht a hp
  have f : exactImage W S u := by
    intro t
    constructor
    · rintro ⟨q,hq,h'⟩
      exact (ok t).mp ⟨q,hq,fun a ha => back a (h' a ha)⟩
    · intro ht
      exact ⟨p t,w t ht,fun a ha => decide_eq_true ⟨t,ht,ha⟩⟩
  intro a
  rw [same_support _ _ xs (first u f) back a (all a)]
  exact decide_eq_true_iff

end NelpRecognition
