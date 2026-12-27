module

public import RootedEdgeSupport.Context
public import RootedEdgeSupport.Metric

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A] {G : Graph A} {e : Link A} {x y : Node A} {l m r : ℕ}

lemma patch_mem {t : Token A} {s : Bool} :
    t ∈ patch G e r s ↔ ∃ u ∈ G, inside G e r u.1 ∧ mask s u = t := by
  simp only [patch,mem_image,mem_filter]
  exact ⟨fun ⟨u,⟨h,j⟩,k⟩ => ⟨u,h,j,k⟩,fun ⟨u,h,j,k⟩ => ⟨u,⟨h,j⟩,k⟩⟩

lemma restricted {s : Bool} : under (patch G e r s) x y → under G x y := by
  rintro ⟨t,h,eq⟩
  obtain ⟨u,hg,_,rfl⟩ := patch_mem.mp h
  exact ⟨u,hg,eq⟩

omit [DecidableEq A] in
lemma near_mono (h : localNode G e l x) (le : l ≤ r) : localNode G e r x := by
  obtain ⟨y,i,k,kb,p⟩ := h
  exact ⟨y,i,k,kb.trans le,p⟩

omit [DecidableEq A] in
lemma next_near (h : localNode G e l x) (a : under G x y) : localNode G e (l+1) y := by
  obtain ⟨z,i,n,le,p⟩ := h
  exact ⟨z,i,n+1,by omega,p.join (.cons a (.nil _))⟩

lemma restrict_path (p : MovePath (under G) x y m)
    (h : localNode G e l x) (le : l + m ≤ r) (s : Bool) :
    MovePath (under (patch G e r s)) x y m := by
  induction p generalizing l with
  | nil => exact .nil _
  | @cons a b c n edge _ ih =>
    have next := next_near h edge
    refine .cons ?_ (ih next (by omega))
    obtain ⟨t,ht,ends⟩ := edge
    have both : inside G e r t.1 := by
      intro z hz
      rw [ends,Sym2.mem_iff] at hz
      rcases hz with rfl|rfl
      · exact near_mono h (by omega)
      · exact near_mono next (by omega)
    exact ⟨mask s t,patch_mem.mpr ⟨t,ht,both,rfl⟩,ends⟩

lemma restrict_near (le : l ≤ r) (s : Bool) :
    localNode (patch G e r s) e l x ↔ localNode G e l x := by
  constructor
  · rintro ⟨y,hy,k,hk,p⟩
    exact ⟨y,hy,k,hk,send id (fun _ _ => restricted) p⟩
  · rintro ⟨y,hy,k,hk,p⟩
    have start : localNode G e 0 y := ⟨y,hy,0,le_rfl,.nil _⟩
    exact ⟨y,hy,k,hk,restrict_path p start (by omega) s⟩

lemma subpatch (G : Graph A) (e : Link A) (le : l ≤ r) (s : Bool) :
    patch (patch G e r s) e l s = patch G e l s := by
  have local_iff (f : Link A) :
      inside (patch G e r s) e l f ↔ inside G e l f := by
    simp only [inside,restrict_near le s]
  have again (u : Token A) : mask s (mask s u) = mask s u := by cases s <;> rfl
  ext t
  rw [patch_mem,patch_mem]
  constructor
  · rintro ⟨u,hu,h,rfl⟩
    obtain ⟨v,hv,_,rfl⟩ := patch_mem.mp hu
    exact ⟨v,hv,(local_iff _).mp h,(again v).symm⟩
  · rintro ⟨u,hu,h,rfl⟩
    exact ⟨mask s u,patch_mem.mpr ⟨u,hu,fun z hz => near_mono (h z hz) le,rfl⟩,
      (local_iff u.1).mpr h,again u⟩

theorem context_refines {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (l r : ℕ) (le : l ≤ r) (s : Bool) (eq : context r s G t = context r s H u) :
    context l s G t = context l s H u := by
  obtain ⟨side,env⟩ := Prod.mk.inj eq
  obtain ⟨p,moved,arrow⟩ := (env_iff _ _ _ _).mp env
  refine Prod.ext side ((env_iff _ _ _ _).mpr ⟨p,?_,arrow⟩)
  rw [← subpatch G t.1 le s,← patch_names,moved,arrow,subpatch _ _ le]

lemma full (G : Graph A) (e : Link A) (r : ℕ) (all : ∀ t ∈ G, inside G e r t.1) :
    patch G e r false = G := by
  ext t
  rw [patch_mem]
  exact ⟨fun ⟨u,hu,_,eq⟩ => (show u = t from eq) ▸ hu,
    fun ht => ⟨t,ht,all t ht,rfl⟩⟩

theorem context_complete {A : Type u} [DecidableEq A] (G H : Graph A) (t u : Token A)
    (r : ℕ) (g : ∀ x ∈ G, inside G t.1 r x.1) (h : ∀ y ∈ H, inside H u.1 r y.1) :
    context r false G t = context r false H u ↔
      ∃ p : Renaming, names p G = H ∧ rename p t.1 = u.1 := by
  unfold context
  rw [full _ _ r g,full _ _ r h,Prod.mk.injEq,env_iff]
  exact ⟨And.right,fun q => ⟨by
    obtain ⟨p,rfl,eq⟩ := q
    rw [←eq,sides_names],q⟩⟩

end Net

end RootedEdgeSupport
