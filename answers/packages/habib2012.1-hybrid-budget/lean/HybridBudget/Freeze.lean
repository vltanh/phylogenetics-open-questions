module

public import HybridBudget.Cut

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {P : V → Prop}

def Fixed (E R : V → V → Prop) (P : V → Prop) (a b : V) := E a b ∧ (P b ∨ R a b)
def Mix (R S : V → V → Prop) (P : V → Prop) (a b : V) :=
  (P b ∧ S a b) ∨ (¬ P b ∧ R a b)

lemma fixed_sub (R : V → V → Prop) (P : V → Prop) : Part (Fixed E R P) E :=
  fun _ _ e => e.1

lemma retains (s : Sel E R) (P : V → Prop) : Part R (Fixed E R P) :=
  fun _ _ t => ⟨s.sub t,.inr t⟩

lemma Sel.compose (s : Sel E R) (t : Sel E S) (P : V → Prop) : Sel E (Mix R S P) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ (a|b)
    · exact t.sub a.2
    exact s.sub b.2
  · intro u v e
    by_cases h : P v
    · obtain ⟨w,p⟩ := t.enter e
      exact ⟨w,.inl ⟨h,p⟩⟩
    obtain ⟨w,p⟩ := s.enter e
    exact ⟨w,.inr ⟨h,p⟩⟩
  rintro a b c (e|e) (f|f)
  · exact t.one e.2 f.2
  · exact (f.1 e.1).elim
  · exact (e.1 f.1).elim
  exact s.one e.2 f.2

lemma Sel.fixed (s : Sel E R) (t : Sel E S) (P : V → Prop) : Sel (Fixed E R P) (Mix R S P) := by
  have d := s.compose t P
  refine ⟨?_,fun _ _ e => d.enter e.1,d.one⟩
  intro u v h
  exact ⟨d.sub h,h.elim (fun q => .inl q.1) (fun q => .inr q.2)⟩

lemma Real.fixed [Fintype V] (g : Real E ρ L X) (s : Sel E R) (P : V → Prop) :
    Real (Fixed E R P) ρ L X := by
  have h := fixed_sub (E:=E) R P
  have reach {u} (p : Path E ρ u) : Path (Fixed E R P) ρ u :=
    path_sub (retains s P) (s.rooted g.toFrame p)
  refine ⟨⟨?_,fun _ _ e => reach (g.start e.1),fun v => (g.pin v).sub (fun _ e => e.1),
    fun v => (g.pout v).sub (fun _ e => e.1),fun _ j =>
      (g.thin (join_sub h j)).sub (fun _ e => e.1)⟩,
    fun _ q => reach (g.route q),fun _ _ q e => g.leaf q e.1,
    fun _ q => (g.tip q).sub (fun _ e => e.1),g.inj⟩
  exact fun v p => g.dag _ (TransGen.mono (fun _ _ t => h t) _ _ p)

lemma join_fixed (s : Sel E R) : Join (Fixed E R P) v ↔ Join E v ∧ P v := by
  constructor
  · intro j
    refine ⟨join_sub (fixed_sub R P) j,?_⟩
    by_contra n
    exact j (fun _ _ e f => s.one (e.2.resolve_left n) (f.2.resolve_left n))
  exact fun h a => h.1 (fun _ _ e f => a ⟨e,.inl h.2⟩ ⟨f,.inl h.2⟩)

lemma mass_fixed [Fintype V] (s : Sel E R) (P : V → Prop) [DecidablePred P] :
    mass (Fixed E R P) = ((joins E).filter P).card := by
  unfold mass
  congr 1
  ext v
  simp [join_fixed s]

lemma mass_split [Fintype V] (s : Sel E R) (P : V → Prop) :
    mass (Fixed E R P) + mass (Fixed E R (fun v => ¬ P v)) = mass E := by
  classical
  rw [mass_fixed s,mass_fixed s]
  exact card_filter_add_card_filter_not _

lemma smaller [Fintype V] (s : Sel E R) (P : V → Prop) (j : Join E v) (h : ¬ P v) :
    mass (Fixed E R P) < mass E := by
  classical
  apply card_lt_card
  refine ⟨fun _ t => mem_joins.mpr ((join_fixed s).mp (mem_joins.mp t)).1,?_⟩
  intro bad
  exact h ((join_fixed s).mp (mem_joins.mp (bad (mem_joins.mpr j)))).2

lemma mixed_in (p : P v) : Mix R S P u v ↔ S u v :=
  ⟨fun t => t.elim (fun a => a.2) (fun a => (a.1 p).elim),fun t => .inl ⟨p,t⟩⟩

lemma mixed_out (p : ¬ P v) : Mix R S P u v ↔ R u v :=
  ⟨fun t => t.elim (fun a => (p a.1).elim) (fun a => a.2),fun t => .inr ⟨p,t⟩⟩

lemma sel_agree (s : Sel E R) (t : Sel E S) (h : ¬ Join E v) : R u v ↔ S u v := by
  have one : One (Inp E v) := not_not.mp h
  constructor
  · intro p
    obtain ⟨a,q⟩ := t.enter (s.sub p)
    rw [one (s.sub p) (t.sub q)]
    exact q
  intro q
  obtain ⟨a,p⟩ := s.enter (t.sub q)
  rw [one (t.sub q) (s.sub p)]
  exact p

end HybridBudget
