module
public import ArityThreshold.Paths
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {s : ℕ} {E F G : Edges s} {a b c d p q u v z : Fin s}

theorem edge_in (e : E a b) : Live E b := Or.inl ⟨_,e⟩
theorem edge_out (e : E a b) : Live E a := Or.inr ⟨_,e⟩

def Tracks (E F : Edges s) :=
  (∀ ⦃a b⦄, F a b → Reach E a b) ∧
  ∀ ⦃a b⦄, Live F a → Live F b → ∀ z, Free E z a b → Free F z a b

theorem Tracks.push (t : Tracks E F) (h : Reach F a b) : Reach E a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (t.1 e)

theorem Tracks.left (t : Tracks E F) (ha : Live F a) (hb : Live F b) (u : a ≠ b)
    (single : ∀ i, F a i ↔ i = z) : Hit E a b z := by
  intro f
  obtain ⟨i,⟨e,_,ne⟩,_⟩ := (t.2 ha hb z f).2.2.cases_head.resolve_left u
  exact ne ((single i).mp e)

theorem Tracks.right (t : Tracks E F) (ha : Live F a) (hb : Live F b) (u : b ≠ a)
    (single : ∀ i, F i b ↔ i = z) : Hit E a b z := by
  intro f
  obtain ⟨i,_,e,ne,_⟩ := (t.2 ha hb z f).2.2.cases_tail.resolve_left u
  exact ne ((single i).mp e)

theorem Live.keep (h : Live E a) (out : ∀ i, E v i ↔ i = q)
    (inc : ∀ i, E i v ↔ i = p) (pv : p ≠ v) (vq : v ≠ q)
    (upd : ∀ i j, F i j ↔ i ≠ v ∧ j ≠ v ∧ (E i j ∨ i = p ∧ j = q))
    (ne : a ≠ v) : Live F a := by
  rcases h with ⟨i,e⟩|⟨j,e⟩
  · by_cases f : i = v
    · subst i
      exact edge_in ((upd p a).mpr ⟨pv,ne,Or.inr ⟨rfl,(out _).mp e⟩⟩)
    exact edge_in ((upd i a).mpr ⟨f,ne,Or.inl e⟩)
  by_cases f : j = v
  · subst j
    exact edge_out ((upd a q).mpr ⟨ne,vq.symm,Or.inr ⟨(inc _).mp e,rfl⟩⟩)
  exact edge_out ((upd a j).mpr ⟨ne,f,Or.inl e⟩)

theorem suppress.live (h : suppress E F) (l : Live F a) : Live E a := by
  obtain ⟨p,v,q,_,_,_,i,j,w⟩ := h
  rcases l with ⟨u,e⟩|⟨u,e⟩
  · rcases ((w _ _).mp e).2.2 with g|⟨_,rfl⟩
    · exact edge_in g
    exact edge_in ((j _).mpr rfl)
  rcases ((w _ _).mp e).2.2 with g|⟨rfl,_⟩
  · exact edge_out g
  exact edge_out ((i _).mpr rfl)

theorem suppress.tracks (h : suppress E F) : Tracks E F := by
  obtain ⟨p,v,q,pv,_,_,i,j,w⟩ := h
  constructor
  · intro a b e
    rcases ((w _ _).mp e).2.2 with g|⟨rfl,rfl⟩
    · exact .single g
    exact (ReflTransGen.single ((i _).mpr rfl)).tail ((j _).mpr rfl)
  have ne {a} (h : Live F a) : a ≠ v := by
    rcases h with ⟨_,e⟩|⟨_,e⟩
    · exact ((w _ _).mp e).2.1
    exact ((w _ _).mp e).1
  intro a b la lb z f
  have r (c) (h : Reach (fun x y => E x y ∧ x ≠ z ∧ y ≠ z) a c) :
      (c ≠ v ∧ Free F z a c) ∨ (c = v ∧ Free F z a p) := by
    induction h with
    | refl => exact Or.inl ⟨ne la,f.1,f.1,.refl⟩
    | @tail c d _ e ih =>
      obtain ⟨e,_,dz⟩ := e
      rcases ih with ⟨cv,g⟩|⟨rfl,g⟩
      · by_cases dv : d = v
        · subst d
          exact Or.inr ⟨rfl,((i c).mp e) ▸ g⟩
        exact Or.inl ⟨dv,g.join (free_edge ((w c d).mpr ⟨cv,dv,Or.inl e⟩) g.2.1 dz)⟩
      have dv : d ≠ c := by intro h; subst d; exact pv ((i c).mp e).symm
      exact Or.inl ⟨dv,g.join (free_edge ((w p d).mpr ⟨pv,dv,Or.inr
        ⟨rfl,(j d).mp e⟩⟩) g.2.1 dz)⟩
  exact ((r b f.2.2).resolve_right (fun h => ne lb h.1)).2

theorem Tracks.next (t : Tracks E F) (h : suppress F G) : Tracks E G :=
  ⟨fun _ _ e => t.push (h.tracks.1 e),
    fun _ _ a b z f => h.tracks.2 a b z (t.2 (h.live a) (h.live b) z f)⟩

theorem Live.initial (l : Live F a) (h : Reach suppress E F) : Live E a := by
  induction h with
  | refl => exact l
  | tail _ e ih => exact ih (e.live l)

end ArityThreshold
