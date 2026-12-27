module

public import ReflectiveLevel.Sides

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

lemma guard_transfer {U : Profile X} (sub : Contains T U) (h : Guard U i j l) :
    Guard T i j l := ⟨fun z => h.1 (sub _ _ _ z),fun z => h.2 (sub _ _ _ z)⟩

lemma guard_after (w : WellFormed T) (a : Above T i j) (b : Above T i l) :
    Guard T j l i := ⟨fun t => b _ ((w.1 _ _ _).mp t),fun t => a _ ((w.1 _ _ _).mp t)⟩

lemma replace_probe (h : Reflective T) (d : DistinctTriple i a b) (e : DistinctTriple j a b)
    (ea : u ≠ i) (eb : u ≠ j) (nb : u ≠ b) (gi : Guard T a u i) (gj : Guard T a u j)
    (q : SameMask T i j u b) : SameMask T i j a b := by
  have w := h.data.2.1
  have x := SameMask.exchange w (Guard.mask h gi
    ⟨d.1.symm,d.2.2,d.2.1⟩ ⟨ea,nb,d.2.1⟩)
  have y := SameMask.exchange w (Guard.mask h gj
    ⟨e.1.symm,e.2.2,e.2.1⟩ ⟨eb,nb,e.2.1⟩)
  exact ⟨x.1.trans (q.1.trans y.1.symm),x.2.1.trans (q.2.1.trans y.2.1.symm),
    x.2.2.trans (q.2.2.trans y.2.2.symm)⟩

lemma probe_test {A : Finset X} (h : Reflective T)
    (probe : ∀ a ∈ A, a ≠ i ∧ a ≠ j)
    (covers : ∀ a, a ≠ i → a ≠ j → ¬ Guard T i j a →
      ∃ u ∈ A, Guard T a u i ∧ Guard T a u j)
    (agree : ∀ a ∈ A, ∀ b ∈ A, SameMask T i j a b)
    (a b) (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) :
    SameMask T i j a b := by
  have w := h.data.2.1
  by_cases ab : a = b
  · subst b
    exact ⟨iff_of_false (fun p => (w.2 _ _ _ p).2.2 rfl) (fun p => (w.2 _ _ _ p).2.2 rfl),
      iff_of_false (fun p => (w.2 _ _ _ p).2.2 rfl) (fun p => (w.2 _ _ _ p).2.2 rfl),
      iff_of_false (fun p => (w.2 _ _ _ p).1 rfl) (fun p => (w.2 _ _ _ p).1 rfl)⟩
  have d : DistinctTriple i a b := ⟨ai.symm,bi.symm,ab⟩
  have e : DistinctTriple j a b := ⟨aj.symm,bj.symm,ab⟩
  by_cases pa : Guard T i j a
  · exact Guard.mask h pa d e
  by_cases pb : Guard T i j b
  · exact SameMask.swap w (Guard.mask h pb ⟨bi.symm,ai.symm,Ne.symm ab⟩ ⟨bj.symm,aj.symm,Ne.symm ab⟩)
  obtain ⟨u,hu,ui,uj⟩ := covers a ai aj pa
  obtain ⟨v,hv,vi,vj⟩ := covers b bi bj pb
  obtain ⟨ki,kj⟩ := probe u hu
  obtain ⟨li,lj⟩ := probe v hv
  by_cases ub : u = b
  · subst u
    exact SameMask.forced w h.data.2.2 d e ui uj
  by_cases uv : u = v
  · subst v
    exact SameMask.forced w h.data.2.2 d e
      (Guard.trans h ui vi.symm ai ki bi) (Guard.trans h uj vj.symm aj kj bj)
  exact replace_probe h d e ki kj ub ui uj (SameMask.swap w (replace_probe h
    ⟨bi.symm,ki.symm,Ne.symm ub⟩ ⟨bj.symm,kj.symm,Ne.symm ub⟩ li lj (Ne.symm uv)
    vi vj (agree _ hv _ hu)))

namespace Stems

variable [Fintype V] [Fintype X] (g : Stems E ρ L p)
include g

noncomputable def probes (i : X) : Finset X := by
  classical
  exact insert (g.last i) ((region (First E p)).erase (g.base i))

lemma probes_same (eq : g.base i = g.base j) : g.probes i = g.probes j := by
  simp only [probes,g.last_eq eq,eq]

lemma probes_avoid (ne : i ≠ g.last i) : i ∉ g.probes i := by
  classical
  intro h
  rcases mem_insert.mp h with t|t
  · exact ne t
  obtain ⟨nb,r⟩ := mem_erase.mp t
  exact nb (first_unique (mem_region.mp r) (g.base_reaches i)).symm

lemma probe_count (i : X) : (g.probes i).card ≤ (region (First E p)).card := by
  classical
  refine (card_insert_le _ _).trans ?_
  rw [card_erase_add_one (mem_region.mpr (g.base_first i))]

lemma covers (w : WellFormed T) (sub : Contains T (Shown E L)) (e : Stroke E p i j)
    (a) (_ai : a ≠ i) (aj : a ≠ j) (ng : ¬ Guard T i j a) :
    ∃ u ∈ g.probes i, Guard T a u i ∧ Guard T a u j := by
  classical
  have eq := g.base_eq (show Chain E p i j from .single e)
  have lead {x y} (f : Chain E p x y) : Above T x y := fun _ t => g.ordered f _ (sub _ _ _ t)
  by_cases h : g.base a = g.base i
  · have after : Chain E p j a := by
      rcases g.line (h.trans eq) with r|r
      · exact (ng (guard_after w (lead (g.before_step e r aj)) (lead r))).elim
      exact r
    have later : Chain E p a (g.last i) := by rw [← g.last_eq h];exact g.last_reaches _
    exact ⟨g.last i,mem_insert_self _ _,guard_after w (lead (.head e after))
      (lead (g.last_reaches _)),guard_after w (lead after) (lead (after.trans later))⟩
  have ext := g.external eq h (fun t => ng (guard_transfer sub t))
  refine ⟨g.base a,mem_insert_of_mem (mem_erase.mpr ⟨h,mem_region.mpr (g.base_first a)⟩),?_,?_⟩
  · exact guard_transfer sub (g.guard (g.base_eq (g.base_reaches a)).symm (ext _ rfl))
  exact guard_transfer sub (g.guard (g.base_eq (g.base_reaches a)).symm (ext _ eq.symm))

end Stems

end ReflectiveLevel
