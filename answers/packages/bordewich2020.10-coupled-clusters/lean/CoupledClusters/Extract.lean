module

public import CoupledClusters.Groups

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}
variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V}

variable {H : Sections N} {G : Row → Finset Arc}

lemma Extraction.entry_path (e : Extraction N P K H G) (ht : t ∈ maximalRows P)
    (p : Below K t c d) : reaches (G t) (H.entry c) (H.entry d) := by
  induction p with
  | refl => exact .refl
  | @tail i j _ h ih =>
    have s := e.sw _ ht
    have m := e.chosen _ ht _ h.1 h.2.1
    have r := extend_path (trunk_sub e.n s) (H.above _ (arc_vertices e.n (s.1 m)).1)
    have eq : H.loc (H.par j (K.choice t j)) = i := by
      have k := h.2.2
      rw [e.donor] at k
      exact k
    rw [eq] at r
    exact (ih.trans r).tail m

lemma Extraction.from_entry (e : Extraction N P K H G) (ht : t ∈ maximalRows P)
    (h : x ∈ region P K t c) : reaches (G t) (H.entry c) (.inl x) := by
  obtain ⟨hx,p⟩ := mem_region.mp h
  have q := e.entry_path ht p
  rw [e.home] at q
  exact q.trans (extend_path (trunk_sub e.n (e.sw _ ht)) (H.above _
    (e.n.2.1 (mem_tips.mpr hx))))

lemma Extraction.mass_desc (e : Extraction N P K H G) (ht : t ∈ maximalRows P) :
    mass P K t (H.loc u) (gather N P K H u) ⊆ desc (G t) P.taxa u := by
  intro x h
  obtain ⟨a,m,k⟩ := mem_biUnion.mp h
  have sub := mass_sub (filter_subset _ _) h
  refine mem_desc.mpr ⟨(mem_region.mp sub).1,?_⟩
  have p := extend_path (trunk_sub e.n (e.sw _ ht)) (gather_mem.mp m).2
  rcases visible k with ⟨rfl,_⟩|⟨j,rfl,b,r⟩
  · exact p
  rw [endpoint_slot] at p
  exact (p.tail (e.chosen _ ht _ b.1 b.2.1)).trans
    (e.from_entry ht (mem_region.mpr ⟨(mem_region.mp sub).1,r⟩))

lemma Extraction.desc_mass (e : Extraction N P K H G) (ht : t ∈ maximalRows P) :
    desc (G t) P.taxa u ⊆ mass P K t (H.loc u) (gather N P K H u) := by
  intro x h
  obtain ⟨hx,p⟩ := mem_desc.mp h
  clear h
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine mem_biUnion.mpr ⟨_,e.at_tip hx,?_⟩
    rw [block_tip,ite_eq_left ⟨hx,by rw [e.home]⟩]
    exact mem_singleton_self _
  | @head u v m _ ih =>
    have s := e.sw _ ht
    have a := s.1 m
    have ends := arc_vertices e.n a
    by_cases hv : v ∈ junction N
    · obtain ⟨b,c,_⟩ := e.crossing a hv
      have sel := e.chosen _ ht _ b c
      rw [H.exactHead _ hv] at sel
      have eq := prev_unique e.n s m sel
      refine mem_biUnion.mpr ⟨slot (H.loc v) (K.choice t (H.loc v)),eq.symm ▸ e.at_slot b c _,?_⟩
      have don : K.donor (H.loc v) (K.choice t (H.loc v)) = H.loc u := by
        rw [e.donor,eq]
      rw [block_slot,ite_eq_left ⟨⟨b,c,don⟩,rfl⟩]
      exact mass_sub (filter_subset _ _) ih
    have q : reaches (trunk N) u v := .single (mem_filter.mpr ⟨a,hv⟩)
    obtain ⟨a,ma,h⟩ := mem_biUnion.mp ih
    refine mem_biUnion.mpr ⟨a,e.gather_sub ends.1 ends.2 q ma,?_⟩
    rw [e.loc_equal ends.1 ends.2 q]
    exact h

lemma Extraction.ok (e : Extraction N P K H G) : TemplateOK P K := by
  let F := fun c => (N.vertices.filter (fun v => H.loc v = c)).image (gather N P K H)
  refine template_of_nested (F := F) e.layout (fun _ h => e.ne h) ?_ ?_ ?_
  · intro c _ S h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp m).2 ▸ (show gather N P K H v ⊆ symbols P K (H.loc v)
      from filter_subset _ _)
  · intro c _ S h U k
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp k
    exact e.nest (mem_filter.mp hu).1 (mem_filter.mp hv).1
  intro t ht C hc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp (e.cover t ht hc)).1
  exact ⟨H.loc u,e.size.symm ▸ H.index _ hu,_,mem_image_of_mem _ (mem_filter.mpr ⟨hu,rfl⟩),
    Subset.antisymm (e.mass_desc ht) (e.desc_mass ht)⟩

/-- `thm:extract` Cutting a displaying network gives a template of its exact rank. -/
theorem Proof.extract {P : Profile} {N : Graph} (n : net N P.taxa)
    (h : ∀ t ∈ P.rows, Displays N P.taxa t) : ∃ K, K.rank = rank N ∧ TemplateOK P K := by
  obtain ⟨K,H,G,e⟩ := extract_exists n h
  exact ⟨K,e.size,e.ok⟩

end
end CoupledClustersChallenge
