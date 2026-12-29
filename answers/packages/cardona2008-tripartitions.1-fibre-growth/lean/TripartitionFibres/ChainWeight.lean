module

public import TripartitionFibres.Weights
public import TripartitionFibres.Degrees

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}

namespace Network
variable {u v : G.Vertex}

theorem weight_le {d : ℕ} (h : ∀ s, G.Counts u v s → s.card ≤ d) :
    G.weight u v ≤ d := Finset.sup_le fun s hs => h s (mem_filter.mp hs).2

theorem Counts.le {s : Finset G.Vertex} (h : G.Counts u v s) : s.card ≤ G.weight u v :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem path_counts {p : List G.Vertex} (h : G.path u v p) :
    G.Counts u v (G.onPath p) := by
  constructor
  · intro x hx
    obtain ⟨hp,hd⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,ha,hb⟩ := path_split h (List.mem_toFinset.mp hp)
    exact ⟨hd,⟨_,ha⟩,⟨_,hb⟩⟩
  · intro x hx y hy
    have hp := List.mem_toFinset.mp (mem_filter.mp hx).1
    have hq := List.mem_toFinset.mp (mem_filter.mp hy).1
    obtain ⟨pre,post,e,ha,hb⟩ := path_split h hp
    rw [e] at hq
    rcases List.mem_append.mp hq with hm | hm
    · obtain ⟨_,_,_,_,hc⟩ := path_split ha (List.mem_append.mpr (Or.inl hm))
      exact Or.inr ⟨_,hc⟩
    · obtain ⟨_,_,_,hc,_⟩ := path_split hb hm
      exact Or.inl ⟨_,hc⟩

theorem covering_path (h : G.Valid) (hr : G.reaches u v)
    (s : Finset G.Vertex) (hc : G.Counts u v s) :
    ∃ p, G.path u v p ∧ s ⊆ G.onPath p := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with rfl | hs
    · obtain ⟨p,hp⟩ := hr
      exact ⟨p,hp,empty_subset _⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image _ (fun x => (G.anc x).card) hs
    have he : G.Counts x v (s.erase x) := by
      refine ⟨fun y hy => ?_,fun a ha b hb =>
        hc.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
      obtain ⟨hne,hh⟩ := mem_erase.mp hy
      exact ⟨(hc.1 y hh).1,(hc.2 x hx y hh).resolve_right (fun hyx =>
        (anc_lt h hyx hne).not_ge (hm y hh)),(hc.1 y hh).2.2⟩
    obtain ⟨p,hp,hp'⟩ := ih (s.erase x) (erase_ssubset hx) (hc.1 x hx).2.2 he
    obtain ⟨q,hq⟩ := (hc.1 x hx).2.1
    obtain ⟨r,hrr,_,mem⟩ := path_join hq hp
    refine ⟨r,hrr,fun y hy => mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem y).mpr ?_),
      (hc.1 y hy).1⟩⟩
    right
    by_cases eq : y = x
    · subst y
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hp.1
      simp
    exact List.mem_toFinset.mp (mem_filter.mp (hp' (mem_erase.mpr ⟨eq,hy⟩))).1

theorem weight_max (G : Network n) (h : G.Valid) (u v : G.Vertex) (hr : G.reaches u v) :
    IsGreatest {a : ℕ | ∃ p, G.path u v p ∧ (G.onPath p).card = a} (G.weight u v) := by
  have hh {p} (hp : G.path u v p) := (path_counts hp).le
  refine ⟨?_,fun _ ⟨p,hp,he⟩ => he ▸ hh hp⟩
  have hn : (univ.filter (G.Counts u v)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Counts]⟩⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image _ Finset.card hn
  obtain ⟨p,hp,he⟩ := covering_path h hr s (mem_filter.mp hs).2
  exact ⟨p,hp,(hh hp).antisymm (weight_le fun t ht =>
    (hm t (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans (card_le_card he))⟩

theorem weight_map {r s : H.Vertex} (f : G.Vertex → H.Vertex)
    (hi : ∀ x y, 2 ≤ G.inDegree x → 2 ≤ G.inDegree y → f x = f y → x = y)
    (hd : ∀ x, 2 ≤ G.inDegree x → 2 ≤ H.inDegree (f x))
    (ha : ∀ x, 2 ≤ G.inDegree x → G.reaches u x → H.reaches r (f x))
    (hb : ∀ x, 2 ≤ G.inDegree x → G.reaches x v → H.reaches (f x) s)
    (hc : ∀ x y, 2 ≤ G.inDegree x → 2 ≤ G.inDegree y →
      G.reaches x y → H.reaches (f x) (f y)) : G.weight u v ≤ H.weight r s := by
  apply weight_le
  intro t ht
  have he : H.Counts r s (t.image f) := by
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨d,i,j⟩ := ht.1 y hy
      exact ⟨hd _ d,ha _ d i,hb _ d j⟩
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact (ht.2 x hx y hy).imp (hc _ _ (ht.1 _ hx).1 (ht.1 _ hy).1)
        (hc _ _ (ht.1 _ hy).1 (ht.1 _ hx).1)
  have hin : Set.InjOn f ↑t := fun x hx y hy => hi _ _ (ht.1 _ hx).1 (ht.1 _ hy).1
  exact (card_image_of_injOn hin).symm.le.trans he.le

theorem forget_set {flag : Bool} (e : G.detailSet flag = H.detailSet flag) :
    G.support = H.support := by
  have aux (K : Network n) : K.support = Prod.fst '' K.detailSet flag := by
    ext key
    rw [mem_support_iff]
    constructor
    · rintro ⟨v,hv,hd⟩
      exact ⟨K.detail flag v,⟨v,rfl,hd⟩,hv⟩
    · rintro ⟨_,⟨v,rfl,hd⟩,rfl⟩
      exact ⟨v,rfl,hd⟩
  rw [aux,aux,e]

theorem collapse_sum (G : Network n) (flag : Bool) (key : Profile n) (T : Finset (Detail n))
    (ht : ∀ x, G.detail flag x ∈ T) :
    G.multiplicity key =
      ∑ d ∈ T, if d.1 = key then G.detailMultiplicity flag d else 0 := by
  let c := fun x => if G.profile x = key then G.inDegree x else 0
  change ∑ x, c x = _
  rw [← sum_fiberwise_of_maps_to (g := G.detail flag) (t := T) (fun x _ => ht x) c]
  refine sum_congr rfl (fun d _ => ?_)
  unfold detailMultiplicity
  conv_rhs => rw [← sum_filter]
  by_cases e : d.1 = key
  · rw [ite_eq_left e]
    exact sum_congr rfl fun x hx => ite_eq_left
      ((congrArg Prod.fst (mem_filter.mp hx).2).trans e)
  · rw [ite_eq_right e]
    exact sum_eq_zero fun x hx => ite_eq_right (fun he =>
      e ((congrArg Prod.fst (mem_filter.mp hx).2.symm).trans he))

theorem forget_mult {flag : Bool}
    (e : G.detailMultiplicity flag = H.detailMultiplicity flag) :
    G.multiplicity = H.multiplicity := by
  let T := (univ.image (G.detail flag)) ∪ (univ.image (H.detail flag))
  funext key
  rw [collapse_sum G flag key T (fun _ => mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
    collapse_sum H flag key T (fun _ => mem_union_right _ (mem_image_of_mem _ (mem_univ _))),e]

end Network

theorem path_weight_max {n : ℕ} (G : Network n) (h : G.Valid)
    (u v : G.Vertex) (hr : G.reaches u v) :
    IsGreatest {a : ℕ | ∃ p, G.path u v p ∧ (G.onPath p).card = a} (G.weight u v) := by
  exact Network.weight_max G h u v hr

end TripartitionFibresChallenge
