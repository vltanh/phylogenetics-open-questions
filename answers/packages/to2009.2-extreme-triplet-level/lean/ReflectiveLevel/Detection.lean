module

public import ReflectiveLevel.Search

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}

lemma Deep.back (e : Link T x y) (q : Deep T k y) : Deep T k x := by
  induction k generalizing x y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z,f,r⟩ := q
    exact ⟨y,e,ih f r⟩

lemma Deep.above (p : Path (Link T) x y) (q : Deep T k y) : Deep T k x := by
  induction p with
  | refl => exact q
  | tail _ e ih => exact ih (Deep.back e q)

lemma Deep.extend (p : Path (Link T) x y) (ne : x ≠ y) (q : Deep T k y) : Deep T (k+1) x := by
  rcases p.cases_head with e|⟨z,f,r⟩
  · exact (ne e).elim
  exact ⟨z,f,q.above r⟩

def Linear (T : Profile X) (A : Finset X) :=
  ∀ i ∈ A, ∀ j ∈ A, Path (Link T) i j ∨ Path (Link T) j i

lemma first_linear {A : Finset X} (h : Linear T A) (ne : A.Nonempty) :
    ∃ a ∈ A, ∀ b ∈ A, Path (Link T) a b := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at ne
  | @insert a A ha ih =>
    by_cases e : A.Nonempty
    · have t : Linear T A :=
        fun _ x _ y => h _ (mem_insert_of_mem x) _ (mem_insert_of_mem y)
      obtain ⟨b,hb,m⟩ := ih t e
      rcases h _ (mem_insert_self _ _) _ (mem_insert_of_mem hb) with q|q
      · refine ⟨a,mem_insert_self _ _,?_⟩
        intro c hc
        rcases mem_insert.mp hc with rfl|p
        · exact .refl
        exact q.trans (m c p)
      refine ⟨b,mem_insert_of_mem hb,?_⟩
      intro c hc
      rcases mem_insert.mp hc with rfl|p
      · exact q
      exact m c p
    rw [not_nonempty_iff_eq_empty.mp e]
    exact ⟨a,mem_insert_self _ _,fun c t => by rw [mem_insert] at t;rw [t.resolve_right (notMem_empty _)]⟩

lemma linear_deep {A : Finset X} (h : Linear T A)
    (lt : k < A.card) (all : ∀ i ∈ A, Path (Link T) x i) : Deep T k x := by
  classical
  induction k generalizing x A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,ha,p⟩ := first_linear h (card_pos.mp (by omega))
    have t : Linear T (A.erase a) := fun _ i _ j => h _ (mem_of_mem_erase i) _ (mem_of_mem_erase j)
    have sm : n < (A.erase a).card := by rw [card_erase_of_mem ha];omega
    obtain ⟨b,hb,q⟩ := first_linear t (card_pos.mp (by omega))
    exact Deep.above (all a ha) (Deep.extend (p b (mem_of_mem_erase hb))
      (mem_erase.mp hb).1.symm (ih t sm q))

lemma deep_linear (h : Reflective T) (cf : CherryFree T) (q : Deep T k x) :
    ∃ A : Finset X, k < A.card ∧ (∀ a ∈ A, Path (Link T) x a) ∧ Linear T A := by
  classical
  induction k generalizing x with
  | zero =>
    refine ⟨{x},by simp,?_,?_⟩
    · intro i hi;rw [mem_singleton.mp hi]
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact .inl .refl
  | succ n ih =>
    obtain ⟨y,t,u⟩ := q
    obtain ⟨A,lt,p,f⟩ := ih u
    have nx : x ∉ A := fun a => t.strict cf (link_order h (p _ a))
    refine ⟨insert x A,by rw [card_insert_of_notMem nx];omega,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|a
      · exact .refl
      exact .head t (p _ a)
    intro a ha b hb
    rcases mem_insert.mp ha with rfl|i <;> rcases mem_insert.mp hb with rfl|j
    · exact .inl .refl
    · exact .inl (.head t (p _ j))
    · exact .inr (.head t (p _ i))
    exact f _ i _ j

theorem detect_run {X : Type} (T : Profile X) (k : ℕ) (x : X) (h : Reflective T)
    (cf : CherryFree T) : Run T k x ↔ Deep T (sides k + 1) x := by
  constructor
  · rintro ⟨y,e,A,lt,all,lin⟩
    exact ⟨y,e,linear_deep lin lt all⟩
  rintro ⟨y,e,q⟩
  exact ⟨y,e,deep_linear h cf q⟩

end ReflectiveLevel
