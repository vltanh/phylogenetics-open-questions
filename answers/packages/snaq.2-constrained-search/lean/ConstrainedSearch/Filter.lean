module

public import ConstrainedSearch.Literal

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

variable {I : Type}

/-- `thm:literal` Negation preserves dependence on at most one bit. -/
theorem complemented (f : Choice H → Prop) (u : unary f) :
    unary (fun x => ¬f x) := by
  rcases u with a|a|⟨h,b,v⟩
  · exact .inr (.inl fun x n => n (a x))
  · exact .inl a
  refine .inr (.inr ⟨h,!b,fun x => ?_⟩)
  change (¬f x) ↔ _
  rw [v]
  cases b <;> simp

/-- `thm:literal` Either polarity of a split test is constant or a literal. -/
theorem displayed_literal (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) (want : Bool) :
    unary (fun x => shows T p x ↔ want = true) := by
  have e : unary (shows T p) := one_switch N one T ok bin root p tax a b
  cases want
  · simpa using complemented _ e
  · simpa using e

variable [DecidableEq H]

/-- `thm:filter` Single flips encode the polarity and the constant obstruction. -/
theorem sample_rule (f : Choice H → Prop) (u : unary f) (x : Choice H) :
    f x ↔ active f ∧ ∀ h, allows f h (x h) := by
  rcases u with a|a|⟨h,b,v⟩
  · exact ⟨fun _ => ⟨.inl (a _),fun i _ => by split <;> apply a⟩,fun _ => a x⟩
  · constructor
    · exact fun p => (a x p).elim
    · rintro ⟨r|⟨i,r⟩,_⟩ <;> exact (a _ r).elim
  have t : f (zero H) ∨ f (oneAt h) := by cases b <;> simp [v,zero,oneAt]
  constructor
  · intro g
    refine ⟨t.imp_right (fun p => ⟨h,p⟩),?_⟩
    intro i e
    by_cases k : h = i
    · subst i
      have d := (v x).mp g
      cases a : x h <;> simp [v,zero,oneAt,← d,a]
    · simp [v,zero,oneAt,k] at e ⊢
      exact e
  · rintro ⟨_,r⟩
    have c := r h t
    cases a : x h <;> simp [a,v,zero,oneAt] at c ⊢ <;> exact c

/-- `thm:filter` A common witness satisfies independent restrictions on each bit. -/
theorem joint_sample (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) (x : Choice H) :
    (∀ i, F i x) ↔ (∀ i, active (F i)) ∧ cylinder (permits F) x := by
  constructor
  · intro p
    have t (i : I) := (sample_rule (F i) (u i) x).mp (p i)
    exact ⟨fun i => (t i).1,fun h i => (t i).2 h⟩
  · rintro ⟨a,b⟩ i
    exact (sample_rule _ (u i) _).mpr ⟨a i,fun h => b h i⟩

/-- `thm:filter` Existence needs no search over joint assignments. -/
theorem feasible (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ b, permits F h b := by
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨a,b⟩ := (joint_sample F u x).mp t
    exact ⟨a,fun h => ⟨x h,b h⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,t⟩ := Classical.axiomOfChoice b
    exact ⟨x,(joint_sample F u x).mpr ⟨a,t⟩⟩

/-- `thm:filter` Pairwise compatibility suffices for one common switching. -/
theorem pairwise_test (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ ∀ i j, ∃ x, F i x ∧ F j x := by
  classical
  constructor
  · rintro ⟨x,p⟩ i j
    exact ⟨x,p i,p j⟩
  intro pair
  apply (feasible F u).mpr
  constructor
  · intro i
    obtain ⟨x,p,_⟩ := pair i i
    exact ((sample_rule _ (u i) x).mp p).1
  intro h
  by_cases yes : permits F h true
  · exact ⟨true,yes⟩
  refine ⟨false,?_⟩
  intro j
  unfold permits at yes
  obtain ⟨i,no⟩ := not_forall.mp yes
  obtain ⟨x,p,q⟩ := pair i j
  have f := ((sample_rule _ (u i) x).mp p).2 h
  have g := ((sample_rule _ (u j) x).mp q).2 h
  cases a : x h with
  | false => exact a ▸ g
  | true => exact (no (a ▸ f)).elim

/-- `prop:weights` Independent switch weights factor over the permissible bits. -/
theorem product [Fintype H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i))
    (p : H → Bool → ℝ) :
    mass (fun x => ∀ i, F i x) p = factor F p := by
  classical
  unfold mass factor
  by_cases k : ∀ i, active (F i)
  · rw [ite_eq_left k,Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.prod_ite_zero]
    simp [joint_sample F u x,k,cylinder]
  · rw [ite_eq_right k]
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun t => k ((joint_sample F u x).mp t).1

/-- `prop:search` A fixed candidate comparison has exactly the same minimizers under screening. -/
theorem search {A : Type} (F : A → I → Choice H → Prop)
    (u : ∀ a i, unary (F a i)) (cost : A → ℝ) (w : A) :
    rankedMin (fun a => ∃ x, ∀ i, F a i x) cost w ↔
      rankedMin (fun a => (∀ i, active (F a i)) ∧ ∀ h, ∃ b, permits (F a) h b) cost w := by
  have e : (fun a => ∃ x, ∀ i, F a i x) =
      (fun a => (∀ i, active (F a i)) ∧ ∀ h, ∃ b, permits (F a) h b) :=
    funext fun a => propext (feasible (F a) (u a))
  rw [e]

end ConstrainedSearch
