module

public import OrderedDisplays.Folding

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

lemma transfer_code (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hi : Realizes G i p) (hi' : Realizes F i q)
    (hr : Path G (some v) r) (hs : Path F (some w) s)
    (hp : r <:+ p) (hq : s <:+ q) (he : length s = length r) :
    naturalName G v = naturalName F w := by
  cases v with
  | inl x =>
    have er := hr.leaf_end S hi.1 hp
    subst r
    have es := hi'.1.dist_rigid T hq (by rw [he,hi.2,hi'.2])
    subst s
    have e := (Option.some.inj (hr.end_unique hi.1)).trans (Option.some.inj (hi'.1.end_unique hs))
    rw [← e]
    rfl
  | inr x =>
    cases w with
    | inl y =>
      have es := hs.leaf_end T hi'.1 hq
      subst s
      have er := hi.1.dist_rigid S hp (by rw [← he,hi.2,hi'.2])
      subst r
      cases hr.end_unique hi.1
    | inr y =>
      have m : Match G F r s := ⟨i,p,q,hi,hi',hp,hq,he.symm⟩
      have en := Set.Subset.antisymm (marked_subset S T C hr hs m)
        (marked_subset T S C.symm hs hr m.symm)
      exact congrArg Sum.inr (Prod.ext en (m.height_eq S T C hr hs))

lemma transfer_suffix (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hi : Realizes G i p) (hi' : Realizes F i q) (hr : Path G z r)
    (hp : r <:+ p) :
    ∃ s y, Path F y s ∧ s <:+ q ∧ length s = length r ∧
      z.map (naturalName G) = y.map (naturalName F) := by
  cases z with
  | none =>
    cases hr
    exact ⟨[],none,.root,bottom_suffix _,rfl,rfl⟩
  | some v =>
    obtain ⟨s,hs,he⟩ := transfer_length S T C hi hi' hr hp
    obtain ⟨w,hw⟩ := nonroot_of_lower hi'.1 hs (by rw [he]; exact hr.positive S)
    have h := transfer_code S T C hi hi' hr hw hp hs he
    exact ⟨s,_,hw,hs,he,congrArg some h⟩

lemma transfer_edge (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (ha : namedGraph G v a) : namedGraph F v a := by
  obtain ⟨v,a,ha,rfl,rfl⟩ := ha
  obtain ⟨r,hr⟩ := S.rooted ha
  obtain ⟨i,p,hi,hp,_⟩ := extend_longest S (.go ha hr)
  obtain ⟨q,hi'⟩ := C.route S hi
  obtain ⟨s,_,hs,hq,he,hv⟩ := transfer_suffix S T C hi hi' (.go ha hr) hp
  cases hs with
  | root => cases hv
  | @go w b s hb hs =>
    obtain ⟨r',_,hr',hp',he',hupar⟩ := transfer_suffix S T C hi hi' hr ((List.suffix_cons _ _).trans hp)
    have low : length r < length ((v,a)::r) := by
      rw [length_cons]
      exact lt_add_of_pos_left _ (S.positive ha)
    have low' : length s < length ((w,b)::s) := by
      rw [length_cons]
      exact lt_add_of_pos_left _ (T.positive hb)
    have hr's := hi'.1.nested T hp' hq (by rw [he,he']; exact low.le)
    have hr's' : r' <:+ s := (List.suffix_cons_iff.mp hr's).resolve_left
      fun e => low.ne (he'.symm.trans ((congrArg length e).trans he))
    obtain ⟨u,_,_,hu,hu',_⟩ := transfer_suffix T S C.symm hi' hi hs
      ((List.suffix_cons _ _).trans hq)
    have hur := hi.1.nested S hu hp (by rw [hu',← he]; exact low'.le)
    have hur' : u <:+ r := (List.suffix_cons_iff.mp hur).resolve_left
      fun e => low'.ne (hu'.symm.trans ((congrArg length e).trans he.symm))
    have le := hr.dist S hur'
    have eq := hs.dist_rigid T hr's' (by rw [he',← hu']; exact le)
    subst r'
    rw [hr'.end_unique hs] at hupar
    rw [length_cons,length_cons,he'] at he
    exact ⟨w,b,hb,Option.some.inj hv,Prod.ext hupar (add_right_cancel he).symm⟩

theorem intrinsic_skeleton (S : Skeleton G) (T : Skeleton F) (C : Coincide G F) :
    namedGraph G = namedGraph F := by
  funext v a
  exact propext ⟨transfer_edge S T C,transfer_edge T S C.symm⟩

lemma registered_name (R : Registered G) (h : Path G (some v) p) : naturalName G v = v := by
  cases v with
  | inl _ => rfl
  | inr m => exact congrArg Sum.inr (Prod.ext (R m p h).symm rfl)

lemma registered_graph (S : Skeleton G) (R : Registered G) : namedGraph G = G := by
  have he : ∀ v a, G v a → naturalName G v = v ∧ a.1.map (naturalName G) = a.1 := by
    intro v a ha
    obtain ⟨p,hp⟩ := S.rooted ha
    refine ⟨registered_name R (.go ha hp),?_⟩
    rcases a with ⟨_|w,d⟩
    · rfl
    · exact congrArg some (registered_name R hp)
  funext v a
  apply propext
  constructor
  · rintro ⟨v,a,ha,rfl,rfl⟩
    rw [(he _ _ ha).1,(he _ _ ha).2]
    exact ha
  · intro ha
    exact ⟨v,a,ha,(he _ _ ha).1.symm,Prod.ext (he _ _ ha).2.symm rfl⟩

theorem skeleton_reconstruction (S : Skeleton G) (T : Skeleton F) (RG : Registered G)
    (RF : Registered F) (C : Coincide G F) : G = F := by
  rw [← registered_graph S RG,← registered_graph T RF,intrinsic_skeleton S T C]

end Network

end OrderedDisplays
