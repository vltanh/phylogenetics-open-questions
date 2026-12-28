import CompatibleClades

namespace ConditionalColless.Grafting
open Finset Subsets

def family (K : Finset (Finset ℕ)) (D : Finset ℕ) := insert D (K ∪ D.image singleton)

/-- A is an immediate child of B in the inclusion poset of all clades. -/
def Child (H : Finset (Finset ℕ)) (A B : Finset ℕ) :=
  A∈H ∧ B∈H ∧ A⊂B ∧ ∀ M∈H,A⊂M → M⊂B → False

theorem Plan.clade_nonempty {D K} (p:Plan D K) : ∀ C∈K,C.Nonempty := by
  induction p with
  | star => simp
  | grow p s _ _ _ _ ih =>
    intro C cm
    rcases mem_insert.mp cm with rfl|cm
    · exact s.nonempty
    · obtain ⟨A,hA,rfl⟩:=mem_image.mp cm
      exact (ih A hA).mono (s.expand_contains _)

theorem Plan.family_ne {D K} (p:Plan D K) {B} (bm:B∈family K D) : B.Nonempty := by
  rcases mem_insert.mp bm with rfl|h
  · exact p.nonempty
  rcases mem_union.mp h with h|h
  · exact p.clade_nonempty _ h
  obtain ⟨i,_,rfl⟩:=mem_image.mp h;exact singleton_nonempty i

theorem Plan.family_sub {D K} (p:Plan D K) {B} (bm:B∈family K D) : B⊆D := by
  rcases mem_insert.mp bm with rfl|h
  · exact Subset.rfl
  rcases mem_union.mp h with h|h
  · exact p.bounded _ h
  obtain ⟨i,hi,rfl⟩:=mem_image.mp h;exact singleton_subset_iff.mpr hi

namespace Site
theorem contract_mono (s : Site) {A B : Finset ℕ} (sub:A⊆B) : s.contract A⊆s.contract B :=
  fun _ h=>mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

theorem expand_le (s : Site) {A B : Finset ℕ} (a:s.clean A) (b:s.clean B) :
    s.expand A⊆s.expand B ↔ A⊆B := by
  refine ⟨fun h=>?_,s.expand_mono⟩
  simpa only [s.contract_expand a,s.contract_expand b] using s.contract_mono h

theorem expand_lt (s : Site) {A B : Finset ℕ} (a:s.clean A) (b:s.clean B) :
    s.expand A⊂s.expand B ↔ A⊂B := by
  rw [Finset.ssubset_def,Finset.ssubset_def,s.expand_le a b,s.expand_le b a]

theorem expand_single (s : Site) (i : ℕ) :
    s.expand {i}=if i=s.anchor then s.taxa else {i} := by
  by_cases h:i=s.anchor
  · subst i;simp [expand,s.anchor_mem]
  · simp [expand,h,Ne.symm h]

theorem expand_some (s : Site) {B : Finset ℕ} (clean:s.clean B) {i} (ib:i∈s.expand B)
    (ii:i∈s.taxa) : s.anchor∈B := by
  by_contra no
  rw [expand,if_neg no] at ib
  exact no (clean i ib ii ▸ ib)

theorem expand_family (s : Site) {D : Finset ℕ} (a:s.anchor∈D) (K : Finset (Finset ℕ)) :
    family (s.extend K) (s.expand D)=(family K D).image s.expand ∪ s.taxa.image singleton := by
  ext C
  have im (i : ℕ) (hi:i∈D) : {i}∈family K D := mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem singleton hi))
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_insert_self ..))
    rcases mem_union.mp h with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_union_left _ (mem_image.mpr ⟨_,im _ a,by simp [expand_single]⟩)
      · obtain ⟨B,hB,rfl⟩:=mem_image.mp h
        exact mem_union_left _ (mem_image_of_mem _ (mem_insert_of_mem (mem_union_left _ hB)))
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      rw [expand,if_pos a] at hi
      rcases mem_union.mp hi with di|si
      · by_cases e:i=s.anchor
        · exact mem_union_right _ (mem_image_of_mem _ (e ▸ s.anchor_mem))
        · exact mem_union_left _ (mem_image.mpr ⟨_,im _ di,by simp [expand_single,e]⟩)
      · exact mem_union_right _ (mem_image_of_mem _ si)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨B,hB,rfl⟩:=mem_image.mp h
      rcases mem_insert.mp hB with rfl|hB
      · exact mem_insert_self ..
      rcases mem_union.mp hB with hB|hB
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_image_of_mem _ hB)))
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp hB
        by_cases e:i=s.anchor
        · rw [expand_single,if_pos e]
          exact mem_insert_of_mem (mem_union_left _ (mem_insert_self ..))
        · rw [expand_single,if_neg e]
          exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (s.expand_contains _ hi)))
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      have incl : s.taxa⊆s.expand D := by rw [expand,if_pos a];exact subset_union_right
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (incl hi)))

end Site

private theorem small {X : Finset ℕ} (ne:X.Nonempty) (i : ℕ) : ¬X⊂{i} := by
  intro h
  have t:=card_lt_card h
  have p:=card_pos.mpr ne
  simp only [card_singleton] at t;omega

private theorem child_old {D K} (p:Plan D K) (s : Site) (a:s.anchor∈D) (c:s.clean D)
    {A B : Finset ℕ} (ma:A∈family K D) (mb:B∈family K D) :
    Child (family (s.extend K) (s.expand D)) (s.expand A) (s.expand B) ↔ Child (family K D) A B := by
  let H:=family K D
  have clean (X) (h:X∈H) := s.clean_sub c (p.family_sub h)
  rw [s.expand_family a]
  constructor
  · rintro ⟨_,_,ab,no⟩
    refine ⟨ma,mb,(s.expand_lt (clean _ ma) (clean _ mb)).mp ab,?_⟩
    intro M mm am mB
    exact no _ (mem_union_left _ (mem_image_of_mem _ mm))
      ((s.expand_lt (clean _ ma) (clean _ mm)).mpr am) ((s.expand_lt (clean _ mm) (clean _ mb)).mpr mB)
  · rintro ⟨_,_,ab,no⟩
    refine ⟨mem_union_left _ (mem_image_of_mem _ ma),mem_union_left _ (mem_image_of_mem _ mb),
      (s.expand_lt (clean _ ma) (clean _ mb)).mpr ab,?_⟩
    intro M mm am mb'
    rcases mem_union.mp mm with old|tip
    · obtain ⟨V,vm,rfl⟩:=mem_image.mp old
      exact no V vm ((s.expand_lt (clean _ ma) (clean _ vm)).mp am) ((s.expand_lt (clean _ vm) (clean _ mb)).mp mb')
    · obtain ⟨i,_,rfl⟩:=mem_image.mp tip
      exact small ((p.family_ne ma).mono (s.expand_contains _)) i am

private theorem only_tip_below {D K} (p:Plan D K) (s : Site) (a:s.anchor∈D) (c:s.clean D)
    {C : Finset ℕ} (cm:C∈family (s.extend K) (s.expand D)) (proper:C⊂s.taxa) :
    ∃ i∈s.taxa,C={i} := by
  rw [s.expand_family a] at cm
  rcases mem_union.mp cm with h|h
  · obtain ⟨B,bm,rfl⟩:=mem_image.mp h
    have clean:=s.clean_sub c (p.family_sub bm)
    have sub: B⊆s.taxa := (s.expand_contains _).trans proper.subset
    obtain ⟨i,hi⟩:=p.family_ne bm
    have an: s.anchor∈B := clean i hi (sub hi) ▸ hi
    rw [Site.expand,if_pos an] at proper
    exact False.elim (proper.not_subset subset_union_right)
  · obtain ⟨j,hj,rfl⟩:=mem_image.mp h;exact ⟨j,hj,rfl⟩

private theorem child_new {D K} (p:Plan D K) (s : Site) (a:s.anchor∈D) (c:s.clean D)
    (many:2≤s.taxa.card) (C : Finset ℕ) :
    Child (family (s.extend K) (s.expand D)) C s.taxa ↔ ∃ i∈s.taxa,C={i} := by
  constructor
  · rintro ⟨cm,_,pr,_⟩;exact only_tip_below p s a c cm pr
  · rintro ⟨i,hi,rfl⟩
    have memS : s.taxa∈family (s.extend K) (s.expand D) := mem_insert_of_mem (mem_union_left _ (mem_insert_self ..))
    have inc : {i}⊆s.taxa := singleton_subset_iff.mpr hi
    refine ⟨?_,memS,Finset.ssubset_iff_subset_ne.mpr ⟨inc,?_⟩,?_⟩
    · rw [s.expand_family a];exact mem_union_right _ (mem_image_of_mem _ hi)
    · intro e;rw [←e,card_singleton] at many;omega
    · intro M mm sm mS
      obtain ⟨j,_,rfl⟩:=only_tip_below p s a c mm mS
      exact small (singleton_nonempty _) j sm

private theorem child_old_exhaust {D K} (p:Plan D K) (s : Site) (a:s.anchor∈D) (c:s.clean D)
    {B : Finset ℕ} (mb:B∈family K D) (large:2≤B.card) (C : Finset ℕ) :
    Child (family (s.extend K) (s.expand D)) C (s.expand B) ↔
      ∃ A,Child (family K D) A B ∧ s.expand A=C := by
  constructor
  · intro h
    have cm:=h.1;rw [s.expand_family a] at cm
    rcases mem_union.mp cm with old|tip
    · obtain ⟨A,ma,rfl⟩:=mem_image.mp old
      exact ⟨A,(child_old p s a c ma mb).mp h,rfl⟩
    obtain ⟨i,si,rfl⟩:=mem_image.mp tip
    have bi:=singleton_subset_iff.mp h.2.2.1.subset
    have cl:=s.clean_sub c (p.family_sub mb)
    have ab:=s.expand_some cl bi si
    have big : {s.anchor}⊂B := Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr ab,fun e=>by rw [←e,card_singleton] at large;omega⟩
    have one : s.clean {s.anchor} := fun _ h _=>mem_singleton.mp h
    have sb := (s.expand_lt one cl).mpr big
    rw [s.expand_single,if_pos rfl] at sb
    by_cases single:s.taxa={i}
    · have hm : {s.anchor}∈family K D := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ a))
      have id : s.expand {s.anchor}={i} := by rw [s.expand_single,if_pos rfl,single]
      rw [←id] at h
      exact ⟨_,(child_old p s a c hm mb).mp h,id⟩
    · have tiplt : {i}⊂s.taxa := Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr si,Ne.symm single⟩
      exact False.elim (h.2.2.2 s.taxa (mem_insert_of_mem (mem_union_left _ (mem_insert_self ..))) tiplt sb)
  · rintro ⟨A,ab,rfl⟩;exact (child_old p s a c ab.1 mb).mpr ab


/-- A vertex of a possibly unresolved phylogeny, with its actual child taxon sets. -/
structure Vertex where
  parent : Finset ℕ
  children : Finset (Finset ℕ)
  deriving DecidableEq

def Site.liftVertex (s : Site) (v : Vertex) : Vertex := ⟨s.expand v.parent,v.children.image s.expand⟩

def Plan.vertices : {D : Finset ℕ} → {K : Finset (Finset ℕ)} → Plan D K → List Vertex
  | _,_,.star D _ => [⟨D,D.image singleton⟩]
  | _,_,.grow p s _ _ _ _ => ⟨s.taxa,s.taxa.image singleton⟩::p.vertices.map s.liftVertex

theorem Plan.parents {D K} (p : Plan D K) (B : Finset ℕ) :
    B∈p.vertices.map Vertex.parent ↔ B∈insert D K := by
  induction p generalizing B with
  | star => simp [vertices]
  | @grow D K p s a c many proper ih =>
    change B∈List.map Vertex.parent (⟨s.taxa,s.taxa.image singleton⟩::p.vertices.map s.liftVertex) ↔ _
    simp only [List.map_cons,List.mem_cons,List.map_map,Site.extend,mem_insert]
    have old : B∈List.map (Vertex.parent ∘ s.liftVertex) p.vertices ↔
        ∃ A,A∈insert D K ∧ s.expand A=B := by
      constructor
      · intro h;obtain ⟨v,vm,e⟩:=List.mem_map.mp h
        exact ⟨v.parent,(ih _).mp (List.mem_map.mpr ⟨_,vm,rfl⟩),e⟩
      · rintro ⟨A,am,e⟩;obtain ⟨v,vm,rfl⟩:=List.mem_map.mp ((ih _).mpr am)
        exact List.mem_map.mpr ⟨_,vm,e⟩
    simp only [old,mem_insert,mem_image]
    aesop

theorem Plan.parent_in_family {D K} (p : Plan D K) {v} (vm:v∈p.vertices) : v.parent∈family K D := by
  rcases mem_insert.mp ((p.parents _).mp (List.mem_map.mpr ⟨_,vm,rfl⟩)) with eq|h
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem (mem_union_left _ h)

private theorem outer_large {D : Finset ℕ} (s : Site) (a:s.anchor∈D) (pr:∃ y∈D,y≠s.anchor) : 2≤D.card := by
  obtain ⟨y,hy,ne⟩:=pr;exact one_lt_card.mpr ⟨y,hy,_,a,ne⟩

theorem Plan.parent_large {D K} (p : Plan D K) (d:2≤D.card) {v} (vm:v∈p.vertices) : 2≤v.parent.card := by
  induction p generalizing v with
  | star X _ =>
    have eq : v=⟨X,X.image singleton⟩ := by simpa [vertices] using vm
    exact eq ▸ d
  | grow p s a _ many pr ih =>
    rcases List.mem_cons.mp vm with rfl|h
    · exact many
    · obtain ⟨V,vM,rfl⟩:=List.mem_map.mp h
      exact (ih (outer_large s a pr) vM).trans (card_le_card (s.expand_contains _))

private theorem star_children (D : Finset ℕ) (d:2≤D.card) (C : Finset ℕ) :
    C∈D.image singleton ↔ Child (family ∅ D) C D := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    have mr : D∈family ∅ D := mem_insert_self ..
    have pr : {x}⊂D := Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,
      fun e=>by rw [←e,card_singleton] at d;omega⟩
    refine ⟨mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx)),mr,pr,?_⟩
    intro M mm a b
    rcases mem_insert.mp mm with eq|other
    · exact b.ne eq
    · obtain ⟨i,_,rfl⟩:=mem_image.mp (show M∈D.image singleton by simpa using other)
      exact small (singleton_nonempty _) i a
  · rintro ⟨cm,_,pr,_⟩
    rcases mem_insert.mp cm with e|h
    · exact False.elim (pr.ne e)
    · simpa using h

/-- Direct inclusion characterization: the clades recorded as children in each
term are exactly the maximal proper hierarchy members below its parent. -/
theorem Plan.children_exact {D K} (p : Plan D K) (d:2≤D.card) {v} (vm:v∈p.vertices) (C) :
    C∈v.children ↔ Child (family K D) C v.parent := by
  induction p generalizing v C with
  | star X _ =>
    have eq : v=⟨X,X.image singleton⟩ := by simpa [vertices] using vm
    subst v;exact star_children _ d C
  | grow p s a c many pr ih =>
    rcases List.mem_cons.mp vm with rfl|h
    · rw [child_new p s a c many]
      exact ⟨fun m=>by obtain ⟨i,hi,rfl⟩:=mem_image.mp m;exact ⟨i,hi,rfl⟩,
        fun ⟨i,hi,e⟩=>mem_image.mpr ⟨i,hi,e.symm⟩⟩
    · obtain ⟨V,vM,rfl⟩:=List.mem_map.mp h
      have dd:=outer_large s a pr
      change C∈V.children.image s.expand ↔ Child _ C (s.expand V.parent)
      rw [child_old_exhaust p s a c (p.parent_in_family vM) (p.parent_large dd vM)]
      simp only [mem_image]
      exact exists_congr fun A=>and_congr (ih dd vM A) Iff.rfl

/-- Each internal clade occurs once in the variance sum. -/
theorem Plan.parents_nodup {D K} (p : Plan D K) : (p.vertices.map Vertex.parent).Nodup := by
  induction p with
  | star => simp [vertices]
  | @grow D K p s a c _ pr ih =>
    change (s.taxa::(p.vertices.map s.liftVertex).map Vertex.parent).Nodup
    have e : (p.vertices.map s.liftVertex).map Vertex.parent=(p.vertices.map Vertex.parent).map s.expand := by
      simp only [List.map_map];rfl
    rw [e,List.nodup_cons]
    have cl (A : Finset ℕ) (m:A∈p.vertices.map Vertex.parent) : s.clean A := by
      obtain ⟨v,vm,rfl⟩:=List.mem_map.mp m
      exact s.clean_sub c (p.family_sub (p.parent_in_family vm))
    refine ⟨?_,ih.map_on fun A am B bm eq=>?_⟩
    · rintro h
      obtain ⟨_,h,eq⟩:=List.mem_map.mp h
      obtain ⟨v,vm,rfl⟩:=List.mem_map.mp h
      have bc:=s.clean_sub c (p.family_sub (p.parent_in_family vm))
      have id:=congrArg s.contract eq
      rw [s.contract_expand bc,s.contract_taxa] at id
      have large:=p.parent_large (outer_large s a pr) vm
      rw [id,card_singleton] at large;omega
    · simpa only [s.contract_expand (cl A am),s.contract_expand (cl B bm)] using congrArg s.contract eq


/-- The block arguments occurring in the subset-sum arithmetic exactly encode
the listed actual taxon clades, using distinct least-taxon representatives. -/
structure Matches (D : Finset ℕ) (w : ℕ→ℕ) (v : Vertex) (b : Block) : Prop where
  domain : ∀ C∈v.children,C.Nonempty ∧ C⊆D
  representatives : b.children=v.children.image representative
  distinct : ∀ A∈v.children,∀ C∈v.children,representative A=representative C → A=C
  weights : ∀ C∈v.children,b.weight (representative C)=∑ i∈C,w i

private theorem rep_single (i : ℕ) : representative {i}=i := by simp [representative]

private theorem expand_rep (s : Site) {C : Finset ℕ} (ne:C.Nonempty) : representative (s.expand C)=representative C := by
  have eg := ne.mono (s.expand_contains C)
  simp only [representative,dif_pos eg,dif_pos ne]
  apply WithTop.coe_injective
  simpa only [coe_min'] using s.expand_min C

private theorem tips_match (X : Finset ℕ) (xn:X.Nonempty) (w : ℕ→ℕ) :
    Matches X w ⟨X,X.image singleton⟩ ⟨X,w,card_pos.mpr xn⟩ := by
  constructor
  · intro C cm;obtain ⟨i,hi,rfl⟩:=mem_image.mp cm;exact ⟨singleton_nonempty _,singleton_subset_iff.mpr hi⟩
  · ext i;change i∈X ↔ i∈(X.image singleton).image representative
    simp [rep_single]
  · intro A ma C mc e
    obtain ⟨i,_,rfl⟩:=mem_image.mp ma;obtain ⟨j,_,rfl⟩:=mem_image.mp mc
    simp only [rep_single] at e;rw [e]
  · intro C cm;obtain ⟨i,_,rfl⟩:=mem_image.mp cm;simp [rep_single]

private theorem lift_matches {D : Finset ℕ} (s : Site) (w : ℕ→ℕ) {v : Vertex} {b : Block}
    (cl:s.clean D) (m:Matches D (s.weights w) v b) : Matches (s.expand D) w (s.liftVertex v) b := by
  constructor
  · intro C cm;obtain ⟨A,am,rfl⟩:=mem_image.mp cm
    exact ⟨(m.domain _ am).1.mono (s.expand_contains _),s.expand_mono (m.domain _ am).2⟩
  · rw [m.representatives]
    change _=(v.children.image s.expand).image representative
    rw [image_image];apply image_congr
    intro A am;exact (expand_rep s (m.domain _ am).1).symm
  · intro A ma C mc e
    obtain ⟨X,xm,rfl⟩:=mem_image.mp ma;obtain ⟨Y,ym,rfl⟩:=mem_image.mp mc
    rw [expand_rep s (m.domain _ xm).1,expand_rep s (m.domain _ ym).1] at e
    exact congrArg s.expand (m.distinct X xm Y ym e)
  · intro C cm;obtain ⟨A,am,rfl⟩:=mem_image.mp cm
    rw [expand_rep s (m.domain _ am).1,m.weights _ am]
    have e := (graft_weight s w (s.clean_sub cl (m.domain _ am).2)).symm
    unfold weight at e;exact_mod_cast e

theorem Plan.blocks_match_children {D K} (p:Plan D K) (w : ℕ→ℕ) :
    List.Forall₂ (Matches D w) p.vertices (p.blocks w) := by
  induction p generalizing w with
  | star X ne => exact .cons (tips_match X ne w) .nil
  | @grow D₀ _ p s a c _ _ ih =>
    apply List.Forall₂.cons
    · have incl : s.taxa⊆s.expand D₀ := by rw [Site.expand,if_pos a];exact subset_union_right
      have m:=tips_match s.taxa s.nonempty w
      exact ⟨fun C h=>⟨(m.domain _ h).1,(m.domain _ h).2.trans incl⟩,m.representatives,m.distinct,m.weights⟩
    · apply List.forall₂_map_left_iff.mpr
      exact (ih (s.weights w)).imp (fun v b h=>lift_matches s w c h)

theorem Matches.leaf_counts {D : Finset ℕ} {v : Vertex} {b : Block} (m : Matches D (fun _=>1) v b)
    {C} (h:C∈v.children) : b.weight (representative C)=C.card := by simpa using m.weights _ h

end ConditionalColless.Grafting
