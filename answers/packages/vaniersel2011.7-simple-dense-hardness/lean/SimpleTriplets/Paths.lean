module

public import SimpleTriplets.Bridge
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets.Network
open Finset Relation

variable {N : Network} {S A B X U : Taxa} {x y : ℕ}

variable {F : Arcs} {e : ℕ × ℕ}

private theorem root_paths (L : N.legal X) (sub : F ⊆ N.arcs)
    (step : ∀ u ∈ N.vertices, u ≠ N.root → 1 ≤ (parents F u).card) :
    ∀ u ∈ N.vertices, reachable F N.root u := by
  classical
  obtain ⟨r,hr⟩ := L.2.2.2.2.2.1
  intro u hu
  by_contra no
  let M := N.vertices.filter (fun v => ¬reachable F N.root v)
  obtain ⟨v,hv,minimal⟩ := exists_min_image M r ⟨u,mem_filter.mpr ⟨hu,no⟩⟩
  obtain ⟨vV,nv⟩ := mem_filter.mp hv
  have nr : v ≠ N.root := by
    intro h
    subst v
    exact nv .refl
  obtain ⟨p,hp⟩ := card_pos.mp (step v vV nr)
  obtain ⟨⟨a,b⟩,edge,_⟩ := mem_image.mp hp
  obtain ⟨ab,eq⟩ := mem_filter.mp edge
  change b = v at eq
  subst b
  have aV := (endpoints L (sub ab)).1
  have noA : ¬reachable F N.root a := fun h => nv (h.tail ab)
  exact (hr (a,v) (sub ab)).not_ge (minimal a (mem_filter.mpr ⟨aV,noA⟩))

theorem all_paths (L : N.legal X) : ∀ u ∈ N.vertices, reachable N.arcs N.root u := by
  apply root_paths L (Subset.refl _)
  intro v hv nr
  have h := L.2.2.2.2.2.2 v hv
  simp only [nr,ite_false,Prod.mk.injEq] at h
  split at h <;> omega

theorem switch_paths (L : N.legal X) (sw : N.switch F) :
    ∀ u ∈ N.vertices, reachable F N.root u :=
  root_paths L sw.1 (fun u hu h => (sw.2 u hu h).ge)

theorem forced_entry (L : N.legal X) (sub : F ⊆ N.arcs) (eq : N.vertices = A ∪ B)
    (only : N.between A B ⊆ {e}) (dis : Disjoint A B) (ax : x ∈ A)
    (by' : y ∈ B) (path : reachable F x y) :
    e.1 ∈ A ∧ e.2 ∈ B ∧ reachable F x e.2 ∧ reachable F e.2 y := by
  induction path with
  | refl => exact (disjoint_left.mp dis ax by').elim
  | @tail u v prev edge ih =>
    have uv : (u,v) ∈ N.arcs := sub edge
    have h := (endpoints L uv).1
    change u ∈ N.vertices at h
    rw [eq,mem_union] at h
    rcases h with au|bu
    · have uvEq := mem_singleton.mp (only (mem_filter.mpr ⟨uv,Or.inl ⟨au,by'⟩⟩))
      subst e
      exact ⟨au,by',prev.tail edge,.refl⟩
    · obtain ⟨a,b,hx,hu⟩ := ih bu
      exact ⟨a,b,hx,hu.tail edge⟩

theorem switch_side (L : N.legal X) (eq : N.vertices = A ∪ B)
    (only : N.between A B ⊆ {e}) (dis : Disjoint A B) (ra : N.root ∈ A)
    (sw : N.switch F) (hx : x ∈ N.vertices) (path : reachable F x y)
    (ya : y ∈ A) {u v : ℕ} (bu : u ∈ B) (bv : v ∈ B)
    (toU : reachable F x u) : reachable F x v := by
  have bs : B ⊆ N.vertices := by rw [eq]; exact subset_union_right
  obtain ⟨ae,_,_,ev⟩ := forced_entry L sw.1 eq only dis ra bv (switch_paths L sw v (bs bv))
  rw [eq,mem_union] at hx
  rcases hx with ax|bx
  · have xe := (forced_entry L sw.1 eq only dis ax bu toU).2.2.1
    exact xe.trans ev
  · have ob : N.between B A ⊆ {e} := by rw [between_comm]; exact only
    have be := (forced_entry L sw.1 (eq.trans (union_comm _ _)) ob dis.symm bx ya path).1
    exact (disjoint_left.mp dis ae be).elim

theorem bridge_sn {T : Profile} (req : WellFormed X T) (fit : Fits N X T)
    (eq : N.vertices = A ∪ B) (only : N.between A B ⊆ {e})
    (dis : Disjoint A B) (ra : N.root ∈ A) : SN T (N.below X B) := by
  intro t ht two bad
  obtain ⟨sub,three,zm⟩ := req t ht
  obtain ⟨F,sw,v,hv,no,path⟩ := fit.2.2 t ht
  obtain ⟨x,hx,ne⟩ := exists_mem_ne (show 1 < (t.1 ∩ N.below X B).card by omega) t.2
  obtain ⟨tx,cx⟩ := mem_inter.mp hx
  have out : ¬ t.1 ⊆ N.below X B := by
    intro h
    rw [inter_eq_left.mpr h] at two
    omega
  obtain ⟨y,ty,cy⟩ := not_subset.mp out
  have ly := fit.1.2.2.1 (mem_image_of_mem N.leaf (sub ty))
  rw [eq,mem_union] at ly
  have ay := ly.resolve_right fun l => cy (mem_filter.mpr ⟨sub ty,l⟩)
  have ny : y ≠ t.2 := fun h => cy (h.symm ▸ bad)
  exact no (switch_side fit.1 eq only dis ra sw hv (path y ty ny) ay
    (mem_filter.mp cx).2 (mem_filter.mp bad).2 (path x tx ne))

theorem nontrivial_cut (L : N.legal X) (hn : 3 ≤ X.card) (hr : Reduced N)
    (eq : N.vertices = A ∪ B) (only : N.between A B ⊆ {e})
    (dis : Disjoint A B) (ra : N.root ∈ A) (nb : B.Nonempty) (nl : e.2 ∉ X.image N.leaf) :
    2 ≤ (N.below X B).card ∧ N.below X B ≠ X := by
  have as' : A ⊆ N.vertices := by rw [eq]; exact subset_union_left
  have bs : B ⊆ N.vertices := by rw [eq]; exact subset_union_right
  have wholeV : N.whole (A ∪ B) := fun _ us _ _ _ _ _ => us.trans eq.subset
  have one := (card_le_card only).trans_eq (card_singleton e)
  obtain ⟨wa,wb⟩ := whole_split wholeV dis one
  obtain ⟨p,pa⟩ := nb
  have be := (forced_entry L (Subset.refl _) eq only dis ra pa (all_paths L p (bs pa))).2.1
  have nr : e.2 ≠ N.root := fun h => disjoint_left.mp dis ra (h ▸ be)
  have low : (N.rim B).card ≤ 1 := by
    rw [side_boundary L dis.symm (eq.trans (union_comm _ _)),between_comm]
    exact one
  refine ⟨lower_population L hn hr bs wb low be nr nl,?_⟩
  obtain ⟨x,hx,ax⟩ := upper_population L hn hr as' wa
    (by rw [side_boundary L dis eq]; exact one) ra
  intro full
  have q : x ∈ N.below X B := full.symm ▸ hx
  exact disjoint_left.mp dis ax (mem_filter.mp q).2

end SimpleTriplets.Network
