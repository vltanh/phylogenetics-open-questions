module

public import TripartitionFibres.Keys

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}

namespace Network
variable {u v : G.Vertex}

def slot (G : Network n) (v : G.Vertex) :=
  ((G.block (G.profile v)).filter (fun w => (G.anc w).card < (G.anc v).card)).card

theorem slot_lt (v : G.Vertex) : G.slot v < (G.block (G.profile v)).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun hh => ?_⟩
  exact (lt_irrefl _ (mem_filter.mp (hh (mem_block.mpr rfl))).2)

theorem slot_strict (e : G.profile u = G.profile v)
    (hv : (G.anc u).card < (G.anc v).card) : G.slot u < G.slot v := by
  unfold slot
  rw [e]
  apply card_lt_card
  refine ⟨?_,fun hh => ?_⟩
  · intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨a,lt_trans b hv⟩
  · exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_block.mpr e,hv⟩))).2

theorem slot_le (h : G.treeChildBinary) (e : G.profile u = G.profile v) :
    G.reaches u v ↔ G.slot u ≤ G.slot v := by
  by_cases he : u = v
  · subst v
    exact iff_of_true (reaches_self _) le_rfl
  rcases chain_compare h e with hr | hr
  · exact iff_of_true hr (slot_strict e (anc_lt h.valid hr he)).le
  · exact iff_of_false (fun hx => he (reaches_antisymm h.valid hx hr))
      (slot_strict e.symm (anc_lt h.valid hr (Ne.symm he))).not_ge

theorem slot_inj (h : G.treeChildBinary) (e : G.profile u = G.profile v)
    (he : G.slot u = G.slot v) : u = v :=
  reaches_antisymm h.valid ((slot_le h e).mpr he.le) ((slot_le h e.symm).mpr he.ge)

theorem slot_exists (h : G.treeChildBinary) (a : Profile n) {m : ℕ}
    (hm : m < (G.block a).card) : ∃ x, G.profile x = a ∧ G.slot x = m := by
  have hi : Set.InjOn G.slot ↑(G.block a) :=
    fun _ hx _ hy he => slot_inj h ((mem_block.mp hx).trans (mem_block.mp hy).symm) he
  have hr : (G.block a).image G.slot = range (G.block a).card := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_range,card_image_of_injOn hi])
    intro i hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    rw [mem_range,← mem_block.mp hv]
    exact slot_lt v
  have he : m ∈ (G.block a).image G.slot := hr.symm ▸ mem_range.mpr hm
  obtain ⟨v,hv,e⟩ := mem_image.mp he
  exact ⟨v,mem_block.mp hv,e⟩

theorem slot_match (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.multiplicity = H.multiplicity) (v : G.Vertex) :
    ∃ w, G.profile v = H.profile w ∧ G.slot v = H.slot w := by
  have hi := slot_lt v
  rw [same_count h t e] at hi
  obtain ⟨w,hp,hs⟩ := slot_exists t (G.profile v) hi
  exact ⟨w,hp.symm,hs.symm⟩

end Network

open Network

structure Aligned (G H : Network n) (e : G.Vertex ≃ H.Vertex) : Prop where
  prof : ∀ v, G.profile v = H.profile (e v)
  inD : ∀ v, G.inDegree v = H.inDegree (e v)
  reach : ∀ v w, G.reaches v w ↔ H.reaches (e v) (e w)
  root : e G.root = H.root
  leaf : ∀ i, e (G.leaf i) = H.leaf i

theorem align (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.multiplicity = H.multiplicity) : ∃ f, Aligned G H f := by
  choose g hg using slot_match h t e
  have hi : Function.Injective g := fun u v h' => slot_inj h
    ((hg u).1.trans ((congrArg H.profile h').trans (hg v).1.symm))
    ((hg u).2.trans ((congrArg H.slot h').trans (hg v).2.symm))
  have hs : Function.Surjective g := by
    intro w
    obtain ⟨v,hv,he⟩ := slot_match t h e.symm w
    exact ⟨v,slot_inj t ((hg v).1.symm.trans hv.symm) ((hg v).2.symm.trans he.symm)⟩
  let f := Equiv.ofBijective g ⟨hi,hs⟩
  have hp : ∀ v, G.profile v = H.profile (f v) := fun v => (hg v).1
  have hr : ∀ v w, G.reaches v w ↔ H.reaches (f v) (f w) := by
    intro v w
    by_cases a : G.profile v = G.profile w
    · rw [slot_le h a,slot_le t ((hp v).symm.trans (a.trans (hp w)))]
      exact (congrArg₂ (· ≤ ·) (hg v).2 (hg w).2).to_iff
    exact reach_transfer h t (hp v) (hp w) a
  have hf : ∀ v, G.firstIn v → H.firstIn (f v) := by
    intro v hv w hw
    obtain ⟨u,rfl⟩ := f.surjective w
    exact (hr _ _).mp (hv u ((hp u).trans (hw.trans (hp v).symm)))
  refine ⟨f,hp,?_,hr,?_,?_⟩
  · intro v
    obtain ⟨u,hu,eu⟩ := first_exists h v
    by_cases a : u = v
    · subst u
      exact top_degree h t (by unfold Network.support; rw [e]) (hp v) hu (hf v hu)
    rw [other_ordinary h hu eu a,other_ordinary t (hf u hu)
      ((hp u).symm.trans (eu.trans (hp v))) (f.injective.ne a)]
  · exact top_root h t (hp _) (hf _ (fun u _ => h.1 u)) rfl
  · intro i
    obtain ⟨v,hv⟩ := f.surjective (H.leaf i)
    have hr' : G.reaches (G.leaf i) v := by
      apply (hr _ _).mpr
      rw [hv,← mem_cluster_iff]
      unfold cluster
      rw [← hp]
      exact (mem_cluster_iff _ _).mpr (reaches_self _)
    exact (congrArg f (tip_dead (leaf_out h i) hr')).trans hv

theorem multiset_reach {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (e : G.multiplicity = H.multiplicity) :
    ∃ f : G.Vertex ≃ H.Vertex, f G.root = H.root ∧
      (∀ i, f (G.leaf i) = H.leaf i) ∧
      (∀ u v, G.reaches u v ↔ H.reaches (f u) (f v)) ∧
      ∀ u, G.inDegree u = H.inDegree (f u) ∧ G.profile u = H.profile (f u) := by
  obtain ⟨f,hf⟩ := align h t e
  exact ⟨f,hf.root,hf.leaf,hf.reach,fun u => ⟨hf.inD u,hf.prof u⟩⟩

end TripartitionFibresChallenge
