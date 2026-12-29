module

public import SparseMasn.Overlap

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}

variable {p p' : Fin v → Fin v} {A B : Set (Fin v)} {T U : Tree n}
    {k : Finset (Fin n)} {i j : Fin n} {z : Fin v} {τ : Option (Fin v)}


def Selected (N : Network n v) (p : Fin v → Fin v) (x y : Fin v) : Prop :=
  N.Edge x y ∧ p y = x

abbrev Sees (N : Network n v) (p : Fin v → Fin v) := Reaches (N.Selected p)

theorem seen_below (see : N.Sees p x y) : N.Below x y :=
  see.map id (fun e => e.1)

theorem choice_exists (d : N.Valid) : ∃ p, N.Choice p := by
  have k : ∀ a, ∃ b, a ≠ N.root → N.Edge b a := by
    intro a
    by_cases ne : a = N.root
    · exact ⟨a, fun k => (k ne).elim⟩
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N.parents a) by
      rcases (d.2.2.2.2.1 a ne).1 with h|h <;> omega)
    exact ⟨b, fun _ => mem_par.mp hb⟩
  exact Classical.axiomOfChoice k

theorem seen_unique (d : N.Valid) (ea : N.Selected p x a) (eb : N.Selected p x b)
    (u : N.Sees p a y) (v' : N.Sees p b y) : a = b := by
  induction y using WellFounded.induction
    (measure (fun y => #(N.ancestors y))).wf with
  | h y ih =>
    rcases u.last with rfl|⟨c,k,e⟩ <;> rcases v'.last with rfl|⟨z,w,f⟩
    · rfl
    · have hx : z = x := f.2.symm.trans ea.2
      exact (no_back d eb.1 (hx ▸ seen_below w)).elim
    · have hx : c = x := e.2.symm.trans eb.2
      exact (no_back d ea.1 (hx ▸ seen_below k)).elim
    · have he : c = z := e.2.symm.trans f.2
      subst z
      exact ih c (up d e.1) k w

/-- The vertices used by a suppressed tree, including the unsuppressed stem. -/
inductive Trace (N : Network n v) (p : Fin v → Fin v) :
    Fin v → Tree n → Set (Fin v) → Prop
  | empty (x : Fin v) : Trace N p x .empty ∅
  | leaf {x : Fin v} {i : Fin n} : N.label x = some i → Trace N p x (.leaf i) {x}
  | step {x a : Fin v} {T : Tree n} {A : Set (Fin v)} : N.Selected p x a → T ≠ .empty → Trace N p a T A →
      Trace N p x T (insert x A)
  | fork {x a b : Fin v} {T U : Tree n} {A B : Set (Fin v)} : N.Selected p x a → N.Selected p x b → a ≠ b →
      T ≠ .empty → U ≠ .empty → Trace N p a T A → Trace N p b U B →
      Trace N p x (.join T U) (insert x (A ∪ B))

theorem Trace.contains (tr : N.Trace p x T A) (ne : T ≠ .empty) : x ∈ A := by
  cases tr <;> simp_all

theorem Trace.sees (tr : N.Trace p x T A) (hy : y ∈ A) : N.Sees p x y := by
  induction tr with
  | empty => contradiction
  | leaf e => exact .inl (Set.mem_singleton_iff.mp hy).symm
  | step e _ _ ih =>
    rcases Set.mem_insert_iff.mp hy with rfl|k
    · exact .refl _
    · exact (Reaches.edge e).trans (ih k)
  | fork e f _ _ _ _ _ ih jh =>
    rcases Set.mem_insert_iff.mp hy with rfl|k|k
    · exact .refl _
    · exact (Reaches.edge e).trans (ih k)
    · exact (Reaches.edge f).trans (jh k)

theorem Trace.reaches (tr : N.Trace p x T A) (hy : y ∈ A) : N.Below x y :=
  seen_below (tr.sees hy)

theorem Trace.rename (tr : N.Trace p x T A)
    (agree : ∀ y ∈ A, y ≠ x → p' y = p y) (d : N.Valid) : N.Trace p' x T A := by
  induction tr with
  | empty => exact .empty _
  | leaf e => exact .leaf e
  | @step x a T A e ne sub ih =>
    have h : ∀ y ∈ A, p' y = p y := fun y hy =>
      agree y (.inr hy) (fun he => no_back d e.1 (he ▸ sub.reaches hy))
    exact .step ⟨e.1,(h a (sub.contains ne)).trans e.2⟩ ne (ih (fun y hy _ => h y hy))
  | @fork x a b T U A B e f ne nt nu ta tb ih jh =>
    have h : ∀ y ∈ A, p' y = p y := fun y hy =>
      agree y (.inr (.inl hy)) (fun he => no_back d e.1 (he ▸ ta.reaches hy))
    have k : ∀ y ∈ B, p' y = p y := fun y hy =>
      agree y (.inr (.inr hy)) (fun he => no_back d f.1 (he ▸ tb.reaches hy))
    exact .fork ⟨e.1,(h a (ta.contains nt)).trans e.2⟩
      ⟨f.1,(k b (tb.contains nu)).trans f.2⟩ ne nt nu
      (ih (fun y hy _ => h y hy)) (jh (fun y hy _ => k y hy))

theorem Trace.permute (tr : N.Trace p x T A) (same : SameTree U T) :
    N.Trace p x U A := by
  induction tr generalizing U with
  | empty => cases same; exact .empty _
  | leaf e => cases same; exact .leaf e
  | step e ne sub ih =>
    apply Trace.step e _ (ih same)
    rintro rfl
    cases same; contradiction
  | fork e f ne nt nu _ _ ih jh =>
    cases same with
    | join a b =>
      exact .fork e f ne (by rintro rfl; cases a; contradiction)
        (by rintro rfl; cases b; contradiction) (ih a) (jh b)
    | swapped a b =>
      rw [Set.union_comm]
      exact .fork f e (Ne.symm ne) (by rintro rfl; cases a; contradiction)
        (by rintro rfl; cases b; contradiction) (jh a) (ih b)

def Avoids (τ : Option (Fin v)) (A : Set (Fin v)) : Prop :=
  ∀ y ∈ A, some y ≠ τ

def Outside (N : Network n v) (τ : Option (Fin v)) (x : Fin v) : Prop :=
  ∀ h, τ = some h → ¬N.Below h x

theorem bypass (d : N.Valid) (lev : N.BlockLevelOne) (hh : N.Hybrid h)
    (e : N.Edge x y) (ne : y ≠ h) (k : N.Below h y) : N.Below h x := by
  obtain hxy | ⟨z,pz,ez⟩ := k.last
  · exact (ne hxy.symm).elim
  by_cases yz : x = z
  · exact yz.symm ▸ pz
  obtain ⟨s,l,m,p⟩ := gall_at d (two_parents d e ez yz)
  rcases p.route d lev k with rfl|o|r
  · contradiction
  · by_cases w : h = s
    · exact w.symm ▸ (p.through (p.parent_on d e)).1
    · exact (p.regular d lev o w hh).elim
  · exact r.trans (p.through (p.parent_on d e)).1

theorem Trace.outside (tr : N.Trace p x T A) (d : N.Valid) (lev : N.BlockLevelOne)
    (hh : N.Hybrid h) (bad : ¬N.Below h x) (avoid : h ∉ A) (k : y ∈ A) :
    ¬N.Below h y := by
  induction tr with
  | empty => contradiction
  | leaf => exact (Set.mem_singleton_iff.mp k).symm ▸ bad
  | step e ne sub ih =>
    simp only [Set.mem_insert_iff,not_or] at avoid k
    rcases k with rfl|k
    · exact bad
    have w := sub.contains ne
    exact ih (fun f => bad (bypass d lev hh e.1 (fun z => avoid.2 (z ▸ w)) f)) avoid.2 k
  | fork e f _ nt nu ta tb ih jh =>
    simp only [Set.mem_insert_iff,Set.mem_union,not_or] at avoid k
    rcases k with rfl|k|k
    · exact bad
    · have w := ta.contains nt
      exact ih (fun i => bad (bypass d lev hh e.1 (fun z => avoid.2.1 (z ▸ w)) i)) avoid.2.1 k
    · have w := tb.contains nu
      exact jh (fun i => bad (bypass d lev hh f.1 (fun z => avoid.2.2 (z ▸ w)) i)) avoid.2.2 k

end Network

end SparseMasn
