module

public import RootBlobImage.CutGraphDefs
public import RootBlobImage.Ports
public import RootBlobImage.RouteImage

@[expose] public section
namespace RootBlobImage

private theorem cut_connected {V : Type*} (G : Region V)
    (S : V → V → Prop) (hS : Chooses G S) (z : V) (hz : spans G S z) :
    (cutGraph G S).Connected := by
  let c : Subtype G.inside := ⟨z,hz.1⟩
  have walk : ∀ x, feeds G S z x →
      ∀ h : G.inside x, (cutGraph G S).Reachable c ⟨x,h⟩ := by
    intro x h
    induction h with
    | refl => exact fun _ => .refl _
    | @tail p q _ e ih =>
      intro hq
      have ne : (⟨p,e.1⟩ : Subtype G.inside) ≠ ⟨q,hq⟩ := by
        intro he
        have hpq : p = q := congrArg Subtype.val he
        have hlt := G.earlier (hS.sub e.2.1)
        exact hlt.ne (congrArg G.rank hpq)
      have adj : (cutGraph G S).Adj ⟨p,e.1⟩ ⟨q,hq⟩ := ⟨ne,.inl e.2.1⟩
      exact (ih e.1).trans adj.reachable
  have reach : ∀ x, (cutGraph G S).Reachable c x :=
    fun x => walk x.val (hz.2.2 _ x.property) x.property
  let : Nonempty (Subtype G.inside) := ⟨c⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem graph_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : V → V → Prop) (hS : Chooses G S) :
    (cutGraph G S).IsTree := by
  classical
  obtain ⟨z,h⟩ := switching_tree G u v a b H
  have hz := h S hS
  let c : Subtype G.inside := ⟨z,hz.1⟩
  have hc := cut_connected G S hS z hz
  let f := fun x : Subtype G.inside =>
    if hp : ∃ y : Subtype G.inside, S y.val x.val then Sym2.mk x hp.choose
    else Sym2.mk x x
  let T := ({c} : Set (Subtype G.inside))ᶜ
  have covered : ∀ x y : Subtype G.inside, S x.val y.val →
      Sym2.mk x y ∈ f '' T := by
    intro x y hxy
    have hr : y.val ≠ G.root :=
      fun he => G.first x.val (he ▸ hS.sub hxy)
    have hne : y ≠ c := fun he => hz.2.1 x.val x.property
      (show S x.val c.val from he ▸ hxy)
    have hp : ∃ x : Subtype G.inside, S x.val y.val := ⟨x,hxy⟩
    have he : hp.choose = x := Subtype.ext ((hS.parent y.val hr).unique hp.choose_spec hxy)
    refine ⟨y,hne,?_⟩
    dsimp only [f]
    rw [dite_eq_left hp,he,Sym2.eq_swap]
  have sub : (cutGraph G S).edgeSet ⊆ f '' T := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hxy
      rcases (((cutGraph G S).mem_edgeSet).mp hxy).2 with h | h
      · exact covered x y h
      · rw [Sym2.eq_swap]
        exact covered y x h
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  have hcard : T.ncard + 1 = Nat.card (Subtype G.inside) := by
    simpa only [Set.ncard_singleton] using
      Set.ncard_compl_add_ncard ({c} : Set (Subtype G.inside))
  rw [Nat.card_coe_set_eq, ← hcard]
  exact Nat.add_le_add_right ((Set.ncard_le_ncard sub).trans Set.ncard_image_le) _

theorem graph_paths {V I : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i)) :
    ∃! paths, traces H S paths := by
  have hp := fun i => (SimpleGraph.isTree_iff_existsUnique_path.mp
    (graph_tree G u v a b H (S i) (hS i))).2 ⟨u,H.left⟩ ⟨v,H.right⟩
  choose p h using fun i => (hp i).exists
  refine ⟨fun i => (p i).edges,fun i => ⟨p i,h i,rfl⟩,?_⟩
  intro q hq
  funext i
  obtain ⟨r,hr,he⟩ := hq i
  exact he.symm.trans (congrArg SimpleGraph.Walk.edges ((hp i).unique hr (h i)))

theorem graph_image {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w f P ↔ ∃ e, Strict e ∧ InFamily f e ∧ attach e = P := by
  constructor
  · rintro ⟨R,_,_,h⟩
    exact (response_image R f P).mp h
  · intro h
    obtain ⟨paths,hp,_⟩ := graph_paths G u v a b H S hS
    let R : RouteData I (Sym2 (Subtype G.inside)) := ⟨paths,w,hw,hs⟩
    exact ⟨R,rfl,hp,(response_image R f P).mpr h⟩

theorem graph_jc {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w .JC P ↔ ∃ e, accepted .JC e ∧ attach e = P := by
  obtain ⟨paths,_,_⟩ := graph_paths G u v a b H S hS
  let R : RouteData I (Sym2 (Subtype G.inside)) := ⟨paths,w,hw,hs⟩
  rw [graph_image G u v a b H S hS w hw hs, ← response_image R, jc_suppression]

end RootBlobImage
