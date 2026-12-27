module
public import ArityThreshold.Defs
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {s : ℕ} {E F : Edges s} {a b c d p q u v z : Fin s}

theorem Free.path (h : Free E z a b) : Reach E a b :=
  ReflTransGen.mono (fun _ _ e => e.1) _ _ h.2.2

theorem Free.join (h : Free E z a b) (g : Free E z b c) : Free E z a c :=
  ⟨h.1,g.2.1,h.2.2.trans g.2.2⟩

theorem free_edge (e : E a b) (u : a ≠ z) (v : b ≠ z) : Free E z a b :=
  ⟨u,v,.single ⟨e,u,v⟩⟩

theorem through (p : Reach E a b) (z : Fin s) :
    Free E z a b ∨ Reach E a z ∧ Reach E z b := by
  induction p with
  | refl =>
    by_cases e : a = z
    · subst z; exact Or.inr ⟨.refl,.refl⟩
    exact Or.inl ⟨e,e,.refl⟩
  | @tail b c _ e ih =>
    rcases ih with f|⟨u,v⟩
    · by_cases h : c = z
      · subst z; exact Or.inr ⟨f.path.tail e,.refl⟩
      exact Or.inl (f.join (free_edge e f.2.1 h))
    exact Or.inr ⟨u,v.tail e⟩

theorem Hit.bounds (h : Hit E a b z) (p : Reach E a b) :
    Reach E a z ∧ Reach E z b := (through p z).resolve_left h

theorem free_left (h : Reach E a b) (bad : ¬ Reach E a z) : Free E z a b :=
  (through h z).resolve_right fun t => bad t.1

theorem free_right (h : Reach E a b) (bad : ¬ Reach E z b) : Free E z a b :=
  (through h z).resolve_right fun t => bad t.2

theorem Hit.chain (p : Hit E a b u) (q : Hit E a b v) (h : Reach E a b) :
    Reach E u v ∨ Reach E v u := by
  by_contra! bad
  obtain ⟨i,j⟩ := p.bounds h
  exact q ((free_right i bad.2).join (free_left j bad.1))

theorem Hit.split (h : Hit E a c z) (b) : Hit E a b z ∨ Hit E b c z := by
  by_cases i : Free E z a b
  · exact Or.inr fun j => h (i.join j)
  exact Or.inl i

theorem hit_start (E : Edges s) (a b) : Hit E a b a := fun h => h.1 rfl
theorem hit_end (E : Edges s) (a b) : Hit E a b b := fun h => h.2.1 rfl

theorem DAG.anti (acy : DAG E) (p : Reach E a b) (q : Reach E b a) : a = b := by
  rcases p.cases_head with h|⟨_,e,g⟩
  · exact h
  exact (acy a (.head' e (g.trans q))).elim

theorem DAG.back (acy : DAG E) (e : E a b) : ¬ Reach E b a :=
  fun p => acy a (.head' e p)

theorem DAG.ne (acy : DAG E) (e : E a b) : a ≠ b := by
  rintro rfl
  exact acy _ (.single e)

def depth (E : Edges s) (a : Fin s) := (univ.filter fun b => Reach E b a).card

theorem DAG.lt (acy : DAG E) (p : Reach E a b) (ne : a ≠ b) : depth E a < depth E b := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.trans p⟩)).mpr ?_
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,.refl⟩,
    fun h => ne (acy.anti p (mem_filter.mp h).2)⟩

theorem DAG.earliest (acy : DAG E) (p : Reach E a b) (ne : a ≠ b) :
    ∃ v, v ≠ a ∧ Hit E a b v ∧ ∀ u, u ≠ a → Hit E a b u → Reach E v u := by
  let A := univ.filter fun v => v ≠ a ∧ Hit E a b v
  obtain ⟨v,hv,lo⟩ := exists_min_image A (depth E)
    ⟨b,mem_filter.mpr ⟨mem_univ _,ne.symm,hit_end _ _ _⟩⟩
  obtain ⟨dv,x⟩ := (mem_filter.mp hv).2
  refine ⟨v,dv,x,fun u du y => ?_⟩
  rcases x.chain y p with w|w
  · exact w
  by_cases h : u = v
  · subst u; exact .refl
  exact ((not_lt.mpr (lo _ (mem_filter.mpr ⟨mem_univ _,du,y⟩))) (acy.lt w h)).elim

theorem DAG.latest (acy : DAG E) (p : Reach E a b) (ne : a ≠ b) :
    ∃ v, v ≠ b ∧ Hit E a b v ∧ ∀ u, u ≠ b → Hit E a b u → Reach E u v := by
  let A := univ.filter fun v => v ≠ b ∧ Hit E a b v
  obtain ⟨v,hv,hi⟩ := exists_max_image A (depth E)
    ⟨a,mem_filter.mpr ⟨mem_univ _,ne,hit_start _ _ _⟩⟩
  obtain ⟨dv,x⟩ := (mem_filter.mp hv).2
  refine ⟨v,dv,x,fun u du y => ?_⟩
  rcases y.chain x p with w|w
  · exact w
  by_cases h : v = u
  · subst u; exact .refl
  exact ((not_lt.mpr (hi _ (mem_filter.mpr ⟨mem_univ _,du,y⟩))) (acy.lt w h)).elim

end ArityThreshold
