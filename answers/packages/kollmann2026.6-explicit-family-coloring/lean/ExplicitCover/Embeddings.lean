module

public import ExplicitCover.Encoding

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {V : Finset ℕ} {E : List Pick} {v h i j : ℕ}

/-- `lem:reference` The reference trees have distinct labels and the prescribed sizes. -/
theorem Proof.references (E : List Pick) (h : ℕ) :
    (combTree E).labels.Nodup ∧ (combTree E).leaves.card = 2 * E.length + 1 ∧
    (perfectFrom h 0).labels.Nodup ∧ (perfectFrom h 0).leaves.card = 4 * 2^h := by
  obtain ⟨a,b,_⟩ := comb_form E 0
  obtain ⟨c,d,_⟩ := perfect_form h 0
  exact ⟨a,b,c,d⟩

lemma comb_valid (hg : ValidGraph V E) :
    ∀ v ∈ V, Target (combTree E) (combTarget E v) ∧ 0 ∈ combTarget E v ∧
      (combTarget E v).card = 1 + (E.filter fun e => e.1 == v || e.2 == v).length := by
  intro v _
  let l : ℕ → ℕ := fun i => 2*i+1
  let r : ℕ → ℕ := fun i => 2*i+2
  have k (z : ℕ) (hz : z ∈ edgeLabels l r E 0 v) : 0 < z ∧ z ≤ 2 * E.length := by
    obtain ⟨j,hj,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (Keys.listing _ _ hg ..).mp hz <;> simp [l,r] <;> omega
  have m : 0 ∉ edgeLabels l r E 0 v := fun e => (Nat.lt_irrefl _ (k 0 e).1)
  refine ⟨⟨insert_nonempty _ _,?_⟩,mem_insert_self _ _,?_⟩
  · intro z hz
    rw [combTree,(comb_form E 0).2.2.2]
    rcases mem_insert.mp hz with e|e
    · exact .inl e
    exact .inr (by simpa using k _ e)
  change (insert 0 (edgeLabels l r E 0 v)).card = _
  rw [card_insert_of_notMem m]
  exact (congrArg (· + 1) (Keys.comb.size hg 0 v)).trans (Nat.add_comm _ _)

/-- `lem:combsize` An anchor and the incident edge bits form a valid target. -/
theorem Proof.comb_target_size (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (v : ℕ) (hv : v ∈ V) :
    Target (combTree E) (combTarget E v) ∧ 0 ∈ combTarget E v ∧
    (combTarget E v).card = 1 + (E.filter fun e => e.1 == v || e.2 == v).length := by
  exact comb_valid hg v hv

lemma comb_relation (hg : ValidGraph V E) (u v : ℕ) (s t : Bool) :
    Opposed ((combTree E).profile (combTarget E u) s)
      ((combTree E).profile (combTarget E v) t) ↔ GraphAdj E u v := by
  have a (j : ℕ) : 0 ∈ combTarget E j := mem_insert_self _ _
  rw [combTree,comb_pair E 0 (a u) (a v)]
  apply Keys.comb.represent hg (F := combTarget E) _ _ _ le_rfl
  · intro v i
    simp [combTarget]
  intro v i
  simp [combTarget]

/-- `thm:comb` The comb construction realizes the input graph on the indexed requests. -/
theorem Proof.comb_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (k : ℕ) :
    (∀ u ∈ V, ∀ v ∈ V, Conflict (combTree E) (combTarget E u) (combTarget E v) ↔
      GraphAdj E u v) ∧
    (Coverable (combTree E) (V.image (combTarget E)) k ↔ Coloring V (GraphAdj E) k) := by
  have t := (Proof.references E 0).1
  have valid : ∀ A ∈ V.image (combTarget E), Target (combTree E) A := by
    intro A h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact (Proof.comb_target_size V E hg v m).1
  have rel : ∀ u ∈ V, ∀ v ∈ V, Conflict (combTree E) (combTarget E u) (combTarget E v) ↔
      GraphAdj E u v := fun u _ v _ => comb_relation hg u v false false
  exact ⟨rel,(Proof.coverable_iff_colorable _ t _ valid k).trans (coloring_map _ _ _ _ rel)⟩

lemma perfect_anchor (E : List Pick) (v h : ℕ) : Anchored 0 (2^h) (perfectTarget h E v) := by
  intro j _ n
  exact mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)

lemma perfect_relation (hg : ValidGraph V E) (hp : E.length ≤ 2^h)
    (u v : ℕ) (s t : Bool) :
    Opposed ((perfectFrom h 0).profile (perfectTarget h E u) s)
      ((perfectFrom h 0).profile (perfectTarget h E v) t) ↔ GraphAdj E u v := by
  rw [perfect_pair h 0 (perfect_anchor E u h) (perfect_anchor E v h)]
  apply Keys.perfect.represent hg (F := perfectTarget h E) _ _ _ hp
  · intro v i
    have ne : 4*i+2 ∉ (range (2^h)).image (fun j => 4*j) := by
      intro m
      obtain ⟨j,_,k⟩ := mem_image.mp m
      omega
    simp only [perfectTarget,mem_union,ne,false_or]
  intro v i
  have ne : 4*i+3 ∉ (range (2^h)).image (fun j => 4*j) := by
    intro m
    obtain ⟨j,_,k⟩ := mem_image.mp m
    omega
  simp only [perfectTarget,mem_union,ne,false_or]

/-- `lem:perfectsize` Anchors and endpoint labels in the balanced reference. -/
theorem Proof.perfect_target (V : Finset ℕ) (E : List Pick) (hg : ValidGraph V E)
    (h : ℕ) (hp : E.length ≤ 2^h) (v : ℕ) :
    Target (perfectFrom h 0) (perfectTarget h E v) ∧
      (perfectTarget h E v).card = 2^h + (E.filter fun e => e.1 == v || e.2 == v).length := by
  let l : ℕ → ℕ := fun i => 4*i+2
  let r : ℕ → ℕ := fun i => 4*i+3
  let C := (range (2^h)).image (fun i => 4*i)
  have hit : 0 ∈ perfectTarget h E v :=
    perfect_anchor E v h 0 le_rfl (by simp)
  refine ⟨⟨⟨_,hit⟩,?_⟩,?_⟩
  · intro x hx
    rw [(perfect_form h 0).2.2]
    rcases mem_union.mp hx with e|e
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      rw [mem_range] at hi
      omega
    obtain ⟨j,hj,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (Keys.listing _ _ hg ..).mp e <;> omega
  have dis : Disjoint C (edgeLabels l r E 0 v) := by
    rw [Finset.disjoint_left]
    intro x m k
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨j,_,⟨_,f⟩|⟨_,f⟩⟩ := (Keys.listing _ _ hg ..).mp k <;> simp [l,r] at f <;> omega
  have size : C.card = 2^h := by
    unfold C
    rw [card_image_of_injective _ (by intro x y h; change 4*x = 4*y at h;omega),card_range]
  change (C ∪ edgeLabels l r E 0 v).card = _
  rw [card_union_of_disjoint dis,size]
  exact congrArg (2^h + ·) (Keys.perfect.size hg 0 v)

/-- `thm:balanced` The padded perfect tree gives the same exact reduction. -/
theorem Proof.perfect_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (h k : ℕ) (hp : E.length ≤ 2^h) :
    (∀ u ∈ V, ∀ v ∈ V,
      Conflict (perfectFrom h 0) (perfectTarget h E u) (perfectTarget h E v) ↔
        GraphAdj E u v) ∧
    (Coverable (perfectFrom h 0) (V.image (perfectTarget h E)) k ↔
      Coloring V (GraphAdj E) k) := by
  have t := (Proof.references E h).2.2.1
  have valid : ∀ A ∈ V.image (perfectTarget h E), Target (perfectFrom h 0) A := by
    intro A a
    obtain ⟨v,_,rfl⟩ := mem_image.mp a
    exact (Proof.perfect_target V E hg h hp v).1
  have rel : ∀ u ∈ V, ∀ v ∈ V, Conflict (perfectFrom h 0) (perfectTarget h E u)
      (perfectTarget h E v) ↔ GraphAdj E u v :=
    fun u _ v _ => perfect_relation hg hp u v false false
  exact ⟨rel,(Proof.coverable_iff_colorable _ t _ valid k).trans (coloring_map _ _ _ _ rel)⟩

end ExplicitCover
