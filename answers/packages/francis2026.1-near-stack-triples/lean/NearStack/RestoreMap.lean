module

public import NearStack.RestoreVisibility

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Restore

variable {N M D E : Network} {f F : ℤ → ℤ} {a b c p q r g u v : ℤ}

variable {x y z : ℤ}

structure Correspond (N M : Network) (f : ℤ → ℤ) : Prop where
  left : N.Normal
  right : M.Normal
  bij : Set.BijOn f ↑N.nodes ↑M.nodes
  arc : ∀ u ∈ N.nodes, ∀ v ∈ N.nodes, rel N.arcs u v ↔ rel M.arcs (f u) (f v)

namespace Correspond

variable (I : Correspond N M f)
include I

lemma inv : ∃ F : ℤ → ℤ, Correspond M N F ∧ Set.InvOn F f ↑N.nodes ↑M.nodes := by
  let F := Function.invFunOn f (↑N.nodes : Set ℤ)
  have hi : Set.InvOn F f ↑N.nodes ↑M.nodes := I.bij.invOn_invFunOn
  have hb : Set.BijOn F ↑M.nodes ↑N.nodes := Set.BijOn.symm hi.symm I.bij
  refine ⟨F,⟨I.right,I.left,hb,?_⟩,hi⟩
  intro u hu v hv
  have h := I.arc _ (hb.mapsTo hu) _ (hb.mapsTo hv)
  rw [hi.2 hu,hi.2 hv] at h
  exact h.symm

lemma pull (hx : x ∈ N.nodes) (e : rel M.arcs y (f x)) :
    ∃ z ∈ N.nodes, f z = y ∧ rel N.arcs z x := by
  obtain ⟨z,hz,eq⟩ := I.bij.surjOn (tail_node e)
  exact ⟨z,hz,eq,(I.arc z hz x hx).mpr (eq.symm ▸ e)⟩

lemma degree (hx : x ∈ N.nodes) : N.inDegree x = M.inDegree (f x) := by
  unfold Network.inDegree
  refine card_bij (fun e _ => (f e.1, f x)) ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    obtain ⟨he,rfl : v = x⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(I.arc _ (tail_node he) _ hx).mp he,rfl⟩
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ h' he
    obtain ⟨e,rfl : v = x⟩ := mem_filter.mp h
    obtain ⟨e',rfl : v' = v⟩ := mem_filter.mp h'
    exact Prod.ext (I.bij.injOn (tail_node e) (tail_node e') (congrArg Prod.fst he)) rfl
  rintro ⟨u,v⟩ h
  obtain ⟨e,eq : v = f x⟩ := mem_filter.mp h
  subst v
  obtain ⟨w,_,hew,hw⟩ := I.pull hx e
  exact ⟨(w,x),mem_filter.mpr ⟨hw,rfl⟩,Prod.ext hew rfl⟩

lemma root : f N.root = M.root := by
  have hn : N.root ∈ N.nodes := mem_insert_self ..
  by_contra ne
  obtain ⟨u,eu⟩ := predecessor I.right (I.bij.mapsTo hn) ne
  obtain ⟨v,_,_,ev⟩ := I.pull hn eu
  exact head_nonroot I.left ev rfl

lemma child (hx : x ∈ N.nodes) (h : ¬ N.ReticChild x) : ¬ M.ReticChild (f x) := by
  rintro ⟨v,hv,ev⟩
  obtain ⟨w,hw,rfl⟩ := I.bij.surjOn (head_node ev)
  exact h ⟨w,mem_filter.mpr ⟨hw,(I.degree hw).trans (mem_filter.mp hv).2⟩,
    (I.arc _ hx _ hw).mpr ev⟩

lemma leaf (hx : x ∈ N.leaves) : f x ∈ M.leaves := by
  have hn := (mem_filter.mp hx).1
  refine mem_filter.mpr ⟨I.bij.mapsTo hn,?_⟩
  by_contra nz
  obtain ⟨⟨u,v⟩,h⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨e,eq : u = f x⟩ := mem_filter.mp h
  subst u
  obtain ⟨w,hw,rfl⟩ := I.bij.surjOn (head_node e)
  exact no_leaf_edge hx ((I.arc _ hn _ hw).mpr e)

lemma avoid (hc : c ∈ N.nodes) (ha : Avoid N c x) : Avoid M (f c) (f x) := by
  have hg : M.root ≠ f c := by
    rw [← I.root]
    exact fun he => ha.1 (I.bij.injOn (mem_insert_self ..) hc he)
  have p := ha.2.2
  clear ha
  induction p with
  | refl => rw [I.root]; exact ⟨hg,hg,.refl⟩
  | @tail u v _ e ih =>
    obtain ⟨ev,_,hne⟩ := mem_filter.mp e
    exact avoid_next ih ((I.arc _ (tail_node ev) _ (head_node ev)).mp ev)
      (fun e' => hne (I.bij.injOn (head_node ev) hc e'))

lemma visible (hc : c ∈ N.nodes) (fix : ∀ x ∈ N.leaves, f x = x) :
    M.visible (f c) = N.visible c := by
  obtain ⟨F,J,hi⟩ := I.inv
  have hc' : f c ∈ M.nodes := I.bij.mapsTo hc
  ext x
  rw [mem_visible I.right,mem_visible I.left]
  constructor
  · rintro ⟨hx,_,hn⟩
    have hx' := J.leaf hx
    have hfx := hi.2 (mem_filter.mp hx).1
    have ex := (fix _ hx').symm.trans hfx
    refine ⟨ex ▸ hx',hc,?_⟩
    intro ha
    have h : f x = x := fix _ (ex ▸ hx')
    exact hn (h ▸ I.avoid hc ha)
  rintro ⟨hx,_,hn⟩
  have hfx := fix x hx
  refine ⟨hfx ▸ I.leaf hx,hc',?_⟩
  intro ha
  have h' := J.avoid hc' ha
  have ex := hi.1 (mem_filter.mp hx).1
  rw [hfx] at ex
  rw [hi.1 hc,ex] at h'
  exact hn h'

end Correspond

end Restore
end NearStackProof
