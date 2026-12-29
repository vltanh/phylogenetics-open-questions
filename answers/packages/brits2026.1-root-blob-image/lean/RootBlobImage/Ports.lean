module

public import RootBlobImage.PortDefs

@[expose] public section
namespace RootBlobImage

private theorem exits_avoiding {V : Type*} {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) (hr : G.inside G.root) : G.arc u a := by
  by_contra hn
  obtain ⟨y, hy, path⟩ := G.avoid b (by rintro rfl; exact H.outR hr)
  have walk : G.inside y := by
    clear hy
    induction path with
    | refl => exact hr
    | @tail x y _ last ih =>
      by_contra ho
      rcases (H.crossing x y ih ho).mp (.inl last.1) with ⟨rfl,rfl⟩ | ⟨_,rfl⟩
      · exact hn last.1
      · exact last.2 rfl
  obtain ⟨z,hz⟩ := G.outgoing y walk
  exact hy z hz

private theorem reverse_ports {V : Type*} {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) : TwoPorts G v u b a :=
  ⟨H.right, H.left, H.outR, H.outL, fun x y hi ho =>
    (H.crossing x y hi ho).trans or_comm⟩

private theorem source_in_cut {V : Type*} [Fintype V] {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) (hr : ¬G.inside G.root) (e : G.arc v b) :
    soleParent G a u := by
  classical
  let T := Finset.univ.filter G.inside
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image T G.rank
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.left⟩⟩
  have hi := (Finset.mem_filter.mp hx).2
  have step : ∀ z, G.arc z x → x = u ∧ z = a := by
    intro z hz
    have ho : ¬G.inside z := fun h => (G.earlier hz).not_ge
      (hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rcases (H.crossing x z hi ho).mp (.inr hz) with h | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim ((G.earlier e).asymm (G.earlier hz))
  obtain ⟨z,hz⟩ := G.incoming x (by rintro rfl; contradiction)
  obtain ⟨rfl,rfl⟩ := step z hz
  exact ⟨hz, fun j hj => (step j hj).2⟩

theorem port_orientation {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) : oriented G u v a b := by
  classical
  by_cases hr : G.inside G.root
  · exact .inl ⟨hr, exits_avoiding H hr, exits_avoiding (reverse_ports H) hr⟩
  let T := Finset.univ.filter G.inside
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image T G.rank
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.left⟩⟩
  have hi := (Finset.mem_filter.mp hx).2
  obtain ⟨y,hy⟩ := G.outgoing x hi
  have ho : ¬G.inside y := fun h => (G.earlier hy).not_ge
    (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rcases (H.crossing x y hi ho).mp (.inl hy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (.inr ⟨hr,source_in_cut (reverse_ports H) hr hy,hy⟩)
  · exact .inr (.inl ⟨hr,source_in_cut H hr hy,hy⟩)

private theorem reverse_entry {V : Type*} {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) (h₁ : soleParent G a u) (h₂ : G.arc v b) :
    (∀ p, G.inside p → ¬G.arc p u) ∧
    (∀ p x, G.inside x → G.arc p x → ¬G.inside p → x = u) := by
  constructor
  · intro p hp h
    exact H.outL ((h₁.2 p h) ▸ hp)
  · intro p x hx hpx ho
    rcases (H.crossing x p hx ho).mp (.inr hpx) with h | ⟨rfl,rfl⟩
    · exact h.1
    · exact False.elim ((G.earlier h₂).asymm (G.earlier hpx))

theorem switching_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) :
    ∃ z, ∀ S : V → V → Prop, Chooses G S → spans G S z := by
  have start : ∃ z, G.inside z ∧ (G.inside G.root → G.root = z) ∧
      (∀ p, G.inside p → ¬G.arc p z) ∧
      (∀ p x, G.inside x → G.arc p x → ¬G.inside p → x = z) := by
    rcases port_orientation G u v a b H with ⟨hr,l,r⟩ | ⟨hr,l,r⟩ | ⟨hr,l,r⟩
    · refine ⟨G.root,hr,fun _ => rfl,fun p _ => G.first p,?_⟩
      intro p x hx hpx ho
      rcases (H.crossing x p hx ho).mp (.inr hpx) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim ((G.earlier l).asymm (G.earlier hpx))
      · exact False.elim ((G.earlier r).asymm (G.earlier hpx))
    · exact ⟨u,H.left,fun h => (hr h).elim,reverse_entry H l r⟩
    · exact ⟨v,H.right,fun h => (hr h).elim,reverse_entry (reverse_ports H) l r⟩
  obtain ⟨z,hz,hroot,hn,hin⟩ := start
  refine ⟨z,fun S hS => ⟨hz,fun p hp h => hn p hp (hS.sub h),?_⟩⟩
  intro x
  induction x using WellFounded.induction (measure G.rank).wf with
  | h x ih =>
    intro hx
    by_cases h : x = z
    · subst x; exact .refl
    have hnr : x ≠ G.root := by
      rintro rfl
      exact h (hroot hx)
    obtain ⟨p,hp,_⟩ := hS.parent x hnr
    have e := hS.sub hp
    have hi : G.inside p := by
      by_contra ho
      exact h (hin p x hx e ho)
    exact (ih p (G.earlier e) hi).tail ⟨hi,hp,hx⟩

end RootBlobImage
