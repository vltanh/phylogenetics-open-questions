module

public import CoupledClusters.Regions

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

lemma maximal_region (hp : good P) (ok : TemplateOK P K)
    (ht : t ∈ maximalRows P) (hC : C ∈ t) :
    ∃ c ≤ K.rank, C ⊆ region P K t c ∧
      ∀ a ∈ symbols P K c, Disjoint C (block P K t c a) ∨ block P K t c a ⊆ C := by
  have l : Layout P K := ⟨ok.1,ok.2.1⟩
  let R := (range (K.rank+1)).filter (fun c => C ⊆ region P K t c)
  have z : 0 ∈ R := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
    by rw [reg_root l]; exact (hp.2.2 _ (mem_filter.mp ht).1).1 _ hC |>.1⟩
  obtain ⟨c,hc,max⟩ := exists_max_image R id ⟨0,z⟩
  refine ⟨c,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hc).1),(mem_filter.mp hc).2,?_⟩
  intro a ha
  rcases symbol_cases ha with ⟨x,hx,m,rfl⟩|⟨j,_,hj,s,_,rfl⟩
  · rw [block_tip,ite_eq_left ⟨hx,m⟩]
    by_cases mem : x ∈ C
    · exact Or.inr (singleton_subset_iff.mpr mem)
    exact Or.inl (disjoint_singleton_right.mpr mem)
  rw [block_slot]
  split
  next h =>
    rcases ok.2.2.2 _ ht _ hC j hj with d|le|le
    · exact Or.inl d
    · exact (not_le_of_gt (selected_increases l h.1)
        (max j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),le⟩))).elim
    exact Or.inr le
  next => exact Or.inr (empty_subset _)

lemma child_small {E G D : Finset V} (d : Disjoint E G) (e : E ∪ G = D)
    (ne : G.Nonempty) : E ⊂ D := by
  subst D
  obtain ⟨a,ha⟩ := ne
  exact ⟨subset_union_left,fun h => disjoint_left.mp d (h (mem_union_right _ ha)) ha⟩

lemma lca (nonempty : C.Nonempty) (ht : t ∈ maximalRows P) (hC : C ∈ t)
    (sub : C ⊆ region P K t c)
    (ok : ∀ a ∈ symbols P K c, Disjoint C (block P K t c a) ∨ block P K t c a ⊆ C)
    (f : Forked (symbols P K c) F)
    (cover : ∀ a b z, LocalTriple P K c a b z → Realizes F a b z) :
    ∃ D ∈ F, mass P K t c D = C := by
  let R := F.filter fun D => C ⊆ mass P K t c D
  have r : symbols P K c ∈ R := mem_filter.mpr ⟨f.root,by rw [region_mass]; exact sub⟩
  obtain ⟨D,h,min⟩ := exists_min_image R card ⟨_,r⟩
  obtain ⟨hd,m⟩ := mem_filter.mp h
  refine ⟨D,hd,Subset.antisymm ?_ m⟩
  intro x hx
  obtain ⟨z,hz,vz⟩ := mem_biUnion.mp hx
  by_contra nx
  have out : Disjoint C (block P K t c z) :=
    (ok _ ((f.parts D hd).2 hz)).resolve_right fun h => nx (h vz)
  have point (E : Finset V) (he : E ∈ F) (lt : E ⊂ D) :
      ∃ a ∈ D, a ∉ E ∧ (block P K t c a).Nonempty ∧ block P K t c a ⊆ C := by
    have no : ¬ C ⊆ mass P K t c E := fun h =>
      not_le_of_gt (card_lt_card lt) (min _ (mem_filter.mpr ⟨he,h⟩))
    obtain ⟨y,hy,ne⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp (m hy)
    have inside := (ok _ ((f.parts D hd).2 ha)).resolve_left fun d => disjoint_left.mp d hy m
    exact ⟨a,ha,fun h => ne (mem_biUnion.mpr ⟨_,h,m⟩),⟨y,m⟩,inside⟩
  have big : 2 ≤ D.card := by
    by_contra! lt
    have eq := card_eq_one.mp (Nat.le_antisymm (Nat.le_of_lt_succ lt) (card_pos.mpr (f.parts _ hd).1))
    obtain ⟨a,rfl⟩ := eq
    obtain ⟨y,hy⟩ := nonempty
    obtain ⟨b,hb,vy⟩ := mem_biUnion.mp (m hy)
    have eq : b = z := (mem_singleton.mp hb).trans (mem_singleton.mp hz).symm
    exact disjoint_left.mp out hy (eq ▸ vy)
  obtain ⟨E,he,G,hg,dis,e⟩ := f.split _ hd big
  obtain ⟨a,ha,ng,na,sa⟩ := point G hg
    (child_small dis.symm ((union_comm _ _).trans e) (f.parts _ he).1)
  obtain ⟨b,hb,ne,nb,sb⟩ := point E he (child_small dis e (f.parts _ hg).1)
  have ae := (mem_union.mp (show a ∈ E ∪ G from e.symm ▸ ha)).resolve_right ng
  have bg := (mem_union.mp (show b ∈ E ∪ G from e.symm ▸ hb)).resolve_left ne
  have az : a ≠ z := fun eq => nx (sa (eq.symm ▸ vz))
  have bz : b ≠ z := fun eq => nx (sb (eq.symm ▸ vz))
  obtain ⟨M,hm,ma,mb,nz⟩ := cover a b z ⟨fun eq => ne (eq ▸ ae),bz,az,
    t,ht,C,hC,sub,ok,na,nb,⟨_,vz⟩,sa,sb,out⟩
  have le : E ⊆ M := ((f.nested _ he _ hm).resolve_left
    (fun h => disjoint_left.mp h ae ma)).resolve_right (fun h => ne (h mb))
  have lg : G ⊆ M := ((f.nested _ hg _ hm).resolve_left
    (fun h => disjoint_left.mp h bg mb)).resolve_right (fun h => ng (h ma))
  exact nz (union_subset le lg (e.symm ▸ hz))

lemma realize_template (hp : good P) (ok : TemplateOK P K) : ∃ F, LocalTrees P K F := by
  let test := fun c F => Forked (symbols P K c) F ∧
    ∀ a b z, LocalTriple P K c a b z → Realizes F a b z
  have ex (c) (hc : c ≤ K.rank) : ∃ F, test c F :=
    (Proof.build_iff (ok.2.2.1 c hc).1).mp (ok.2.2.1 c hc).2
  let F := fun c => if h : c ≤ K.rank then (ex c h).choose else ∅
  have has (c) (hc : c ≤ K.rank) : test c (F c) := by
    simpa only [F,hc,↓reduceDIte] using (ex c hc).choose_spec
  refine ⟨F,fun c hc => (has c hc).1,?_⟩
  intro t ht C hC
  have size := ((hp.2.2 t (mem_filter.mp ht).1).1 C hC).2.1
  obtain ⟨c,hc,sub,ok⟩ := maximal_region hp ok ht hC
  exact ⟨c,hc,lca (card_pos.mp (by omega : 0 < C.card)) ht hC sub ok
    (has c hc).1 (has c hc).2⟩

lemma intersection_below (h : x ∈ region P K t c) (g : x ∈ region P K t d) :
    Below K t c d ∨ Below K t d c :=
  below_comp (mem_region.mp h).2 (mem_region.mp g).2

lemma mass_laminar (l : Layout P K) (sub : S ⊆ symbols P K d) :
    Laminar (mass P K t d S) (region P K t c) := by
  rcases disjoint_or_nonempty_inter (mass P K t d S) (region P K t c) with dis|⟨x,hx⟩
  · exact Or.inl dis
  obtain ⟨h,g⟩ := mem_inter.mp hx
  rcases intersection_below g (mass_sub sub h) with p|p
  · exact Or.inr (Or.inl ((mass_sub sub).trans (region_mono p)))
  by_cases e : d = c
  · subst d
    exact Or.inr (Or.inl (mass_sub sub))
  obtain ⟨a,_,ha⟩ := reg_block (P := P) p e
  rcases mass_dichotomy (t := t) (c := d) l S a with ha'|ha'
  · exact Or.inr (Or.inr (ha.trans ha'))
  exact Or.inl (ha'.mono_right ha)

lemma expose_component (l : Layout P K) (sub : S ⊆ symbols P K d)
    (h : C = mass P K t d S) (inside : C ⊆ region P K t c)
    (ne : a ≠ b) (va : (block P K t c a).Nonempty) (vb : (block P K t c b).Nonempty)
    (vz : (block P K t c z).Nonempty) (sa : block P K t c a ⊆ C)
    (sb : block P K t c b ⊆ C) (out : Disjoint C (block P K t c z)) :
    c = d ∧ a ∈ S ∧ b ∈ S ∧ z ∉ S := by
  subst C
  obtain ⟨x,hx⟩ := va
  obtain ⟨y,hy⟩ := vb
  obtain ⟨w,hw⟩ := vz
  have e : c = d := by
    by_contra no
    rcases intersection_below (inside (sa hx)) (mass_sub sub (sa hx)) with p|p
    · obtain ⟨u,_,m⟩ := reg_block (P := P) p no
      exact ne ((block_unique l hx (m (mass_sub sub (sa hx)))).trans
        (block_unique l (m (mass_sub sub (sb hy))) hy))
    obtain ⟨u,_,m⟩ := reg_block (P := P) p (Ne.symm no)
    have le := (mass_dichotomy (c := d) (t := t) l S u).resolve_right
      (fun dis => disjoint_left.mp dis (sa hx) (m (inside (sa hx))))
    exact disjoint_left.mp out (le (m (block_sub (block_mem ⟨w,hw⟩) hw))) hw
  subst d
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp (sa hx)
  obtain ⟨v,hv,n⟩ := mem_biUnion.mp (sb hy)
  exact ⟨rfl,block_unique l m hx ▸ hu,block_unique l n hy ▸ hv,
    fun h => disjoint_left.mp out (mem_biUnion.mpr ⟨_,h,hw⟩) hw⟩

lemma template_of_nested {F : ℕ → Family} (l : Layout P K)
    (ne : ∀ c ≤ K.rank, (symbols P K c).Nonempty)
    (sub : ∀ c ≤ K.rank, ∀ S ∈ F c, S ⊆ symbols P K c)
    (nest : ∀ c ≤ K.rank, Nested (F c))
    (cover : ∀ t ∈ maximalRows P, ∀ C ∈ t, ∃ d ≤ K.rank, ∃ S ∈ F d, mass P K t d S = C) :
    TemplateOK P K := by
  refine ⟨l.donor,l.home,fun c hc => ⟨ne c hc,nested_compatible (nest c hc) ?_⟩,?_⟩
  · intro a b z h
    obtain ⟨ab,_,_,t,ht,C,hC,inside,_,va,vb,vz,sa,sb,out⟩ := h
    obtain ⟨d,hd,S,hS,e⟩ := cover _ ht _ hC
    obtain ⟨rfl,x,y,w⟩ := expose_component l (sub d hd S hS) e.symm inside ab va vb vz sa sb out
    exact ⟨S,hS,x,y,w⟩
  intro t ht C hC c hc
  obtain ⟨d,hd,S,hS,rfl⟩ := cover _ ht _ hC
  exact mass_laminar l (sub d hd S hS)

/-- `thm:local` Local compatibility is equivalent to realizing each cluster as a visible mass. -/
theorem Proof.template_iff {P : Profile} {K : Template} (hp : good P) :
    TemplateOK P K ↔ Layout P K ∧ ∃ F, LocalTrees P K F := by
  refine ⟨fun ok => ⟨⟨ok.1,ok.2.1⟩,realize_template hp ok⟩,?_⟩
  rintro ⟨l,F,trees,cover⟩
  exact template_of_nested l (fun c h => ((trees c h).parts _ (trees c h).root).1)
    (fun c h _ m => ((trees c h).parts _ m).2) (fun c h => (trees c h).nested) cover

end
end CoupledClustersChallenge
