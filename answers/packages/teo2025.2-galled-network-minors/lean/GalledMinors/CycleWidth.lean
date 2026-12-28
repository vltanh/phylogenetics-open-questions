module

public import GalledMinors.Cuts
public import GalledMinors.MinorWidth

@[expose] public section
namespace GalledMinors

noncomputable section

theorem parent_route {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (p q r : V) (hp : A p r) (hq : A q r) :
    Relation.ReflTransGen (off (Undirected A) r) p q := by
  have aux (u : V) (hu : A u r) :
      Relation.ReflTransGen (off (Undirected A) r) o u := by
    apply Relation.ReflTransGen.mono _
      _ _ (root_path_outside A o r u (h.reachable u) (outside_parent A o h r u hu))
    rintro x y ⟨hx,hy,hxy⟩
    refine ⟨?_,?_,Or.inl hxy⟩
    · intro he; subst x; exact hx .refl
    · intro he; subst y; exact hy .refl
  let _ : Std.Symm (off (Undirected A) r) :=
    ⟨fun _ _ h' => ⟨h'.2.1,h'.1,h'.2.2.symm⟩⟩
  exact (Std.Symm.symm _ _ (aux p hp)).trans (aux q hq)

theorem first_contact {V : Type} (R : V → V → Prop) (p q u : V)
    (hpq : p ≠ q) (h : Relation.ReflTransGen R p u) :
    Relation.ReflTransGen (off R q) p u ∨
      ∃ v, Relation.ReflTransGen (off R q) p v ∧ R v q := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail x y _ hxy ih =>
    rcases ih with h'|h'
    · by_cases he : y = q
      · subst y
        exact Or.inr ⟨x,h',hxy⟩
      have hn : x ≠ q := by
        rcases h'.cases_tail with rfl|⟨z,_,hz⟩
        · exact hpq
        · exact hz.2.1
      exact Or.inl (h'.tail ⟨hn,he,hxy⟩)
    · exact Or.inr h'

theorem cycle_bag {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (p q r : V) (hp : R p r) (hq : R q r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : Relation.ReflTransGen (off R r) p q) : 2 ≤ k := by
  classical
  let S : Set V := {u | Relation.ReflTransGen (off (off R r) q) p u}
  have hs (u : V) (hu : u ∈ S) : u ≠ q ∧ u ≠ r := by
    rcases Relation.ReflTransGen.cases_tail hu with rfl|⟨_,_,hv⟩
    · exact ⟨hpq,hpr⟩
    · exact ⟨hv.2.1,hv.2.2.2.1⟩
  have path (u : V) (hu : u ∈ S) :
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) p u := by
    change Relation.ReflTransGen (off (off R r) q) p u at hu
    induction hu with
    | refl => exact .refl
    | @tail x y h' hxy ih => exact ih.tail ⟨h',h'.tail hxy,hxy.2.2.2.2⟩
  rcases first_contact (off R r) p q q hpq hr with h'|⟨v,hv,hvq⟩
  · exact False.elim ((hs q h').1 rfl)
  obtain ⟨P,hP,hp',hv',hS⟩ := path_predicate R t k ht he S p v .refl (path v hv)
  let L : Fin 3 → Finset V → Prop := ![P,(fun b => q ∈ b),(fun b => r ∈ b)]
  have hc : ∀ i, runs t (L i) := by
    intro i
    fin_cases i
    · exact hP
    · exact ht.run q
    · exact ht.run r
  obtain ⟨a,ha,hpa,hra⟩ := he p r hp
  obtain ⟨b,hb,hqb,hrb⟩ := he q r hq
  obtain ⟨c,hc',hvc,hqc⟩ := he v q hvq.2.2
  have ho : ∀ i j, hit t (fun z => L i z ∧ L j z) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨a,ha,hp' a hpa,hp' a hpa⟩
    · exact ⟨c,hc',hv' c hvc,hqc⟩
    · exact ⟨a,ha,hp' a hpa,hra⟩
    · exact ⟨c,hc',hqc,hv' c hvc⟩
    · exact ⟨b,hb,hqb,hqb⟩
    · exact ⟨b,hb,hqb,hrb⟩
    · exact ⟨a,ha,hra,hp' a hpa⟩
    · exact ⟨b,hb,hrb,hqb⟩
    · exact ⟨b,hb,hrb,hrb⟩
  obtain ⟨z,hz,hz'⟩ := bag_helly t ht.join L hc ho
  obtain ⟨u,hu,huz⟩ := hS z (hz' 0)
  have hqz : q ∈ z := hz' 1
  have hrz : r ∈ z := hz' 2
  have hsub : ({u,q,r} : Finset V) ⊆ z := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨huz,hqz,hrz⟩
  have hcard := (Finset.card_le_card hsub).trans (ht.size z hz)
  obtain ⟨huq,hur⟩ := hs _ hu
  simp [huq,hur,hqr] at hcard
  omega

theorem hybrid_width {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (r : V) (hr : Hybrid A r) (k : ℕ) (hw : Width (Undirected A) k) : 2 ≤ k := by
  obtain ⟨t,ht,_,he⟩ := hw
  obtain ⟨p,q,hpq,ha⟩ := hr
  have hp : A p r := (ha p).mpr (Or.inl rfl)
  have hq : A q r := (ha q).mpr (Or.inr rfl)
  have hne (x : V) (hx : A x r) : x ≠ r := by
    intro hh; subst x; exact h.acyclic r (.single hx)
  exact cycle_bag _ t k ht he p q r (Or.inl hp) (Or.inl hq) hpq
    (hne _ hp) (hne _ hq) (parent_route A o h p q r hp hq)

end

end GalledMinors
