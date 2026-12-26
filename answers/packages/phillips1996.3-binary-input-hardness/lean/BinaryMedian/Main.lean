module

public import BinaryMedian.Defs

@[expose] public section

namespace BinaryMedian

/-- The graph realization of the three-edge subdivision and its optimum shift. -/
def oddSubdivisionStatement {n m : ℕ} (g : Graph n m) : Prop :=
    ∃ H : Graph (n+2*m) (3*m), ∃ color : Fin (n+2*m) → Fin 3,
      Colored H color ∧
      (∀ a b, adjacent H a b ↔ ∃ e j,
        replacedEdge g e j = (a,b) ∨ replacedEdge g e j = (b,a)) ∧
      independence H = independence g + m ∧
      (∀ I, independent H I → ∃ J, independent g J ∧ I.card ≤ J.card + m)

/-- The graph-to-binary-profile construction. -/
def binaryCompletionStatement {n m k : ℕ} (g : Graph n m) (_hn : 0 < n)
    (_hk : 3 ≤ k) (color : Fin n → Fin k) (_proper : Colored g color) : Prop :=
    ∃ P : Profile (Taxon g k) k, ∃ J, Realization g color P J

private theorem clade_sub_leaves {α : Type} [DecidableEq α] (t : Binary α) :
    ∀ C ∈ binaryClades t, C ⊆ (leaves t).toFinset := by
  induction t with
  | leaf x => simp [binaryClades]
  | join l r ihl ihr =>
    intro C hC
    rw [binaryClades,Finset.mem_insert] at hC
    rw [leaves,List.toFinset_append]
    rcases hC with rfl | hC
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.mp hC with h | h
      · exact (ihl C h).trans Finset.subset_union_left
      · exact (ihr C h).trans Finset.subset_union_right

/-- Distinctly labelled binary inputs yield compatible clade families. -/
theorem binary_clades_hierarchy {α : Type} [DecidableEq α] (t : Binary α)
    (hn : (leaves t).Nodup) : hierarchy (properClades t) := by
  have h : hierarchy (binaryClades t) := by
    induction t with
    | leaf x => simp [binaryClades,hierarchy]
    | join l r ihl ihr =>
      have ⟨hl,hr,hd⟩ := List.nodup_append.mp hn
      intro a ha b hb
      rw [binaryClades,Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · have hb' : b ∈ binaryClades (.join l r) := by
          rw [binaryClades,Finset.mem_insert]
          exact hb
        exact Or.inr (Or.inr (by
          simpa [leaves,List.toFinset_append] using clade_sub_leaves (.join l r) b hb'))
      rcases hb with rfl | hb
      · have ha' : a ∈ binaryClades (.join l r) := by
          rw [binaryClades,Finset.mem_insert]
          exact Or.inr ha
        exact Or.inr (Or.inl (by
          simpa [leaves,List.toFinset_append] using clade_sub_leaves (.join l r) a ha'))
      have hdis : Disjoint (leaves l).toFinset (leaves r).toFinset := by
        rw [Finset.disjoint_left]
        intro x hxl hxr
        exact hd x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact ihl hl a ha b hb
      · exact Or.inl (hdis.mono (clade_sub_leaves l a ha) (clade_sub_leaves r b hb))
      · exact Or.inl (hdis.symm.mono (clade_sub_leaves r a ha) (clade_sub_leaves l b hb))
      · exact ihr hr a ha b hb
  intro a ha b hb
  exact h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)

private theorem anchor_mem {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (t : ℕ) (i : Fin (width g z + 2)) :
    (Sum.inr ⟨z,i⟩ : Taxon g k) ∈ anchor g z t ↔ i.val < t + 2 := by
  simp [anchor]

private theorem tail_mem {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j : ℕ) (i : Fin (width g z + 2)) :
    (Sum.inr ⟨z,i⟩ : Taxon g k) ∈ tail g z j ↔ 0 < i.val ∧ i.val < j + 2 := by
  simp [tail]

/-- Lemma 2: a private prefix conflicts exactly with its earlier anchors. -/
theorem tail_conflicts {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j t : ℕ) (hj : 1 ≤ j ∧ j ≤ width g z) (_ht : t ≤ width g z) :
    (¬ compatible (anchor g z t) (tail g z j)) ↔ t < j := by
  constructor
  · intro h
    by_contra! h'
    apply h
    refine Or.inr (Or.inr ?_)
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (anchor_mem g z t i).mpr (by
      have hi' := (Finset.mem_filter.mp hi).2.2
      omega)
  · intro hjt hcomp
    let p : Fin (width g z + 2) := ⟨0, by omega⟩
    let q : Fin (width g z + 2) := ⟨1, by omega⟩
    let u : Fin (width g z + 2) := ⟨j+1, by omega⟩
    have hp := (anchor_mem g z t p).mpr (by simp [p])
    have hp' : (Sum.inr ⟨z,p⟩ : Taxon g k) ∉ tail g z j := by simp [tail_mem,p]
    have hq := (anchor_mem g z t q).mpr (by simp [q])
    have hq' := (tail_mem g z j q).mpr (by simp [q])
    have hu := (tail_mem g z j u).mpr ⟨by simp [u], by simp [u]⟩
    have hu' : (Sum.inr ⟨z,u⟩ : Taxon g k) ∉ anchor g z t := by
      rw [anchor_mem]
      simp only [u]
      omega
    rcases hcomp with hdis | hasub | htsub
    · exact (Finset.disjoint_left.mp hdis hq) hq'
    · exact hp' (hasub hp)
    · exact hu' (htsub hu)

/-- Theorem 3: the core conflicts recover the edges of the colored graph. -/
theorem core_conflicts {n m k : ℕ} (g : Graph n m) (u v : Fin n) (different : u ≠ v) :
    (¬ compatible (core (k := k) g u) (core (k := k) g v)) ↔ adjacent g u v := by
  have own (x : Fin n) : (Sum.inl (.inl x) : Taxon g k) ∈ core g x := by simp [core]
  have other_vertex (x y : Fin n) (h : x ≠ y) :
      (Sum.inl (.inl x) : Taxon g k) ∉ core g y := by
    simp [core,block,h]
  have edge_mem (x : Fin n) (e : Fin m) :
      (Sum.inl (.inr e) : Taxon g k) ∈ core g x ↔
        x = (g.endpoints e).1 ∨ x = (g.endpoints e).2 := by
    simp [core,block,incidence]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Or.inl
    rw [Finset.disjoint_left]
    intro x hu hv
    rcases x with x | ⟨z,i⟩
    · rcases x with x | e
      · have xe : x = u := by simpa [core,block] using hu
        exact other_vertex u v different (xe ▸ hv)
      · have he := (edge_mem u e).mp hu
        have he' := (edge_mem v e).mp hv
        apply hn
        refine ⟨e,?_⟩
        rcases he with he | he <;> rcases he' with he' | he'
        · exact (different (he.trans he'.symm)).elim
        · exact Or.inl (Prod.ext he.symm he'.symm)
        · exact Or.inr (Prod.ext he'.symm he.symm)
        · exact (different (he.trans he'.symm)).elim
    · have label (w : Fin n) (hw : (Sum.inr ⟨z,i⟩ : Taxon g k) ∈ core g w) :
          vertexGroup (k := k) w = z := by
        simp [core,block,Finset.mem_image] at hw
        exact hw.1
      have he := (label u hu).trans (label v hv).symm
      exact different (Fin.ext (congrArg (fun z : Group n k => z.val) he))
  · rintro ⟨e,he⟩ hcomp
    have heu : (Sum.inl (.inr e) : Taxon g k) ∈ core g u := by
      rcases he with he | he <;> simp [edge_mem,he]
    have hev : (Sum.inl (.inr e) : Taxon g k) ∈ core g v := by
      rcases he with he | he <;> simp [edge_mem,he]
    rcases hcomp with hdis | huv | hvu
    · exact (Finset.disjoint_left.mp hdis heu) hev
    · exact other_vertex u v different (huv (own u))
    · exact other_vertex v u different.symm (hvu (own v))

/-- Core families realize graph independence with one unit of weight per natural vertex. -/
theorem core_family {n m k : ℕ} (g : Graph n m) (I : Finset (Fin n)) :
    let C := I.image (core (k := k) g)
    C.card = I.card ∧ C ⊆ cores g ∧ (hierarchy C ↔ independent g I) := by
  have injective_core : Function.Injective (core (k := k) g) := by
    intro u v he
    have h : (Sum.inl (.inl u) : Taxon g k) ∈ core g u := by simp [core]
    rw [he] at h
    simpa [core,block] using h
  intro C
  refine ⟨Finset.card_image_of_injective I injective_core,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  · constructor
    · intro hh u hu v hv hadj
      have hne : u ≠ v := by
        intro he
        subst v
        obtain ⟨e,he | he⟩ := hadj
        · exact g.distinct e (congrArg Prod.fst he |>.trans (congrArg Prod.snd he).symm)
        · exact g.distinct e (congrArg Prod.fst he |>.trans (congrArg Prod.snd he).symm)
      exact (core_conflicts (k := k) g u v hne).mpr hadj
        (hh _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩) _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
    · intro hi a ha b hb
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      by_cases he : u = v
      · exact Or.inr (Or.inl (he ▸ Finset.Subset.refl _))
      · by_contra h
        exact hi u hu v hv ((core_conflicts g u v he).mp h)

/-- Deleting an endpoint of every induced edge builds the graph witness in the subdivision proof. -/
theorem recover_independent {n m : ℕ} (g : Graph n m) (S : Finset (Fin n)) :
    let induced := Finset.univ.filter (fun e : Fin m =>
      (g.endpoints e).1 ∈ S ∧ (g.endpoints e).2 ∈ S)
    ∃ J ⊆ S, independent g J ∧ S.card ≤ J.card + induced.card := by
  intro induced
  let deleted := induced.image (fun e => (g.endpoints e).1)
  let J := S \ deleted
  have hdel : deleted ⊆ S := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp he).2.1
  have hsub : J ⊆ S := Finset.sdiff_subset
  refine ⟨J,hsub,?_,?_⟩
  · intro a ha b hb hadj
    obtain ⟨e,he | he⟩ := hadj
    · have he' : e ∈ induced := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [he]; exact ⟨hsub ha,hsub hb⟩⟩
      exact (Finset.mem_sdiff.mp ha).2
        (Finset.mem_image.mpr ⟨e,he',congrArg Prod.fst he⟩)
    · have he' : e ∈ induced := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [he]; exact ⟨hsub hb,hsub ha⟩⟩
      exact (Finset.mem_sdiff.mp hb).2
        (Finset.mem_image.mpr ⟨e,he',congrArg Prod.fst he⟩)
  · calc
      S.card = J.card + deleted.card := (Finset.card_sdiff_add_card_eq_card hdel).symm
      _ ≤ J.card + induced.card := Nat.add_le_add_left Finset.card_image_le _

/-- A selected set on the subdivided paths rounds to an independent set in the input graph. -/
theorem subdivision_rounding {n m : ℕ} (g : Graph n m)
    (S : Finset (Fin n)) (left right : Finset (Fin m))
    (hmid : Disjoint left right)
    (hleft : ∀ e ∈ left, (g.endpoints e).1 ∉ S)
    (hright : ∀ e ∈ right, (g.endpoints e).2 ∉ S) :
    ∃ I, independent g I ∧ S.card + left.card + right.card ≤ I.card + m := by
  let induced := Finset.univ.filter (fun e : Fin m =>
    (g.endpoints e).1 ∈ S ∧ (g.endpoints e).2 ∈ S)
  have hdis : Disjoint induced (left ∪ right) := by
    rw [Finset.disjoint_left]
    intro e he hu
    have ⟨h1,h2⟩ := (Finset.mem_filter.mp he).2
    exact (Finset.mem_union.mp hu).elim (fun h => hleft e h h1) (fun h => hright e h h2)
  have hcard := Finset.card_le_univ (induced ∪ (left ∪ right))
  rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hmid,Fintype.card_fin] at hcard
  obtain ⟨I,_,hi,hs⟩ := recover_independent g S
  exact ⟨I,hi,by
    change S.card ≤ I.card + induced.card at hs
    omega⟩

/-- An independent set extends by choosing exactly one internal vertex on every replaced edge. -/
theorem subdivision_extension {n m : ℕ} (g : Graph n m) (S : Finset (Fin n))
    (hS : independent g S) :
    ∃ left right : Finset (Fin m), Disjoint left right ∧ left.card + right.card = m ∧
      (∀ e ∈ left, (g.endpoints e).1 ∉ S) ∧
      (∀ e ∈ right, (g.endpoints e).2 ∉ S) := by
  let left := Finset.univ.filter (fun e : Fin m => (g.endpoints e).1 ∉ S)
  let right := Finset.univ \ left
  have hd : Disjoint left right := Finset.disjoint_sdiff
  have hfull : left ∪ right = Finset.univ := by
    ext e
    simp [right]
  refine ⟨left,right,hd,?_,?_,?_⟩
  · rw [← Finset.card_union_of_disjoint hd,hfull,Finset.card_univ,Fintype.card_fin]
  · exact fun e he => (Finset.mem_filter.mp he).2
  · intro e he hs
    have hn := (Finset.mem_sdiff.mp he).2
    have hl : (g.endpoints e).1 ∈ S := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact hS _ hl _ hs ⟨e, Or.inl (by cases g.endpoints e; rfl)⟩

/-- The local exchange gains strictly when a group is not filled exclusively with anchors. -/
theorem group_exchange (k width anchors tails joins : ℕ) (hk : 3 ≤ k)
    (ha : anchors ≤ width + 1) (ht : tails ≤ width) (hj : joins ≤ width)
    (hjoin : 0 < joins → anchors = 0)
    (htail : joins = 0 → 0 < tails → anchors + tails ≤ width + 1) :
    (k - 1) * anchors + tails + joins ≤ (k - 1) * (width + 1) ∧
      (anchors < width + 1 ∨ 0 < tails ∨ 0 < joins →
        (k - 1) * anchors + tails + joins < (k - 1) * (width + 1)) := by
  let missing := width + 1 - anchors
  have hm : width + 1 = anchors + missing := by dsimp [missing]; omega
  have htwo : 2 * missing ≤ (k - 1) * missing :=
    Nat.mul_le_mul_right _ (by omega)
  have hmargin : (k - 1) * (width + 1) =
      (k - 1) * anchors + (k - 1) * missing := by
    rw [hm,Nat.mul_add]
  have hstrict (h : anchors < width + 1 ∨ 0 < tails ∨ 0 < joins) :
      tails + joins < 2 * missing := by
    by_cases hpos : 0 < joins
    · have hz := hjoin hpos
      dsimp [missing]
      omega
    have hz : joins = 0 := by omega
    by_cases hpos' : 0 < tails
    · have hb := htail hz hpos'
      dsimp [missing]
      omega
    · rcases h with h | h | h <;> dsimp [missing] <;> omega
  refine ⟨?_,?_⟩
  · by_cases he : anchors < width + 1 ∨ 0 < tails ∨ 0 < joins
    · have htj := hstrict he
      rw [hmargin]
      omega
    · push Not at he
      simp only [show tails = 0 by omega, show joins = 0 by omega,
        show anchors = width + 1 by omega, Nat.add_zero, le_refl]
  · intro h
    have htj := hstrict h
    rw [hmargin]
    omega

private theorem anchor_in_block {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j : ℕ) : anchor g z j ⊆ block g z := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem anchor_mono {n m k : ℕ} (g : Graph n m) (z : Group n k)
    {a b : ℕ} (hab : a ≤ b) : anchor g z a ⊆ anchor g z b := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (anchor_mem g z b i).mpr ((anchor_mem g z a i).mp hx |>.trans_le (by omega))

private theorem block_disjoint {n m k : ℕ} (g : Graph n m) {z w : Group n k}
    (hne : z ≠ w) : Disjoint (block g z) (block g w) := by
  rw [Finset.disjoint_left]
  intro x hx hw
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hw
  exact hne (congrArg Sigma.fst (Sum.inr.inj he)).symm

private theorem anchor_core {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j : ℕ) (v : Fin n) : compatible (anchor g z j) (core g v) := by
  by_cases he : z = vertexGroup v
  · refine Or.inr (Or.inl ?_)
    intro x hx
    have hb := anchor_in_block g z j hx
    rw [he] at hb
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)
  · apply Or.inl
    rw [Finset.disjoint_left]
    intro x hx hcore
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp [core,block,Finset.mem_image] at hcore
    exact he hcore.1.symm

private theorem anchor_count {n m k : ℕ} (g : Graph n m) (z : Group n k) :
    (anchors g z).card = width g z + 1 := by
  unfold anchors
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb he
  have distinguish (u v : ℕ) (hv : v ≤ width g z) (huv : u < v) :
      anchor g z u ≠ anchor g z v := by
    let i : Fin (width g z + 2) := ⟨v+1,by omega⟩
    intro h
    have hin := (anchor_mem g z v i).mpr (by simp [i])
    rw [← h] at hin
    have hlt := (anchor_mem g z u i).mp hin
    change v+1 < u+2 at hlt
    omega
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rcases lt_trichotomy a b with h | h | h
  · exact (distinguish a b (by omega) h he).elim
  · exact h
  · exact (distinguish b a (by omega) h he.symm).elim

private theorem anchor_pairwise_disjoint {n m k : ℕ} (g : Graph n m) :
    ((Finset.univ : Finset (Group n k)) : Set (Group n k)).PairwiseDisjoint (anchors g) := by
  intro z _ w _ hne
  change Disjoint (anchors g z) (anchors g w)
  rw [Finset.disjoint_left]
  intro a hz hw
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l,_,he⟩ := Finset.mem_image.mp hw
  let i : Fin (width g z + 2) := ⟨0,by omega⟩
  have hi := (anchor_mem g z j i).mpr (by simp [i])
  exact (Finset.disjoint_left.mp (block_disjoint g hne) (anchor_in_block g z j hi))
    (anchor_in_block g w l (he ▸ hi))

private theorem anchor_support {n m k : ℕ} (g : Graph n m)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k)
    (J : Group n k → Finset (Cluster (Taxon g k))) (built : Realization g color P J)
    (z : Group n k) {a : Cluster (Taxon g k)} (ha : a ∈ anchors g z) :
    supportWeight P a = k - 1 := by
  unfold supportWeight
  have he : (Finset.univ.filter (fun i => a ∈ properClades (P i))) =
      Finset.univ.erase (owner color z) := by
    ext i
    simp [built.anchorSupport z a ha i]
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

private theorem all_anchors_value {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k)
    (J : Group n k → Finset (Cluster (Taxon g k))) (built : Realization g color P J) :
    value P (everyAnchor g) = anchorBase g k := by
  classical
  unfold value everyAnchor anchorBase
  rw [Finset.sum_biUnion (anchor_pairwise_disjoint g),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = ∑ _a ∈ anchors g z, (k-1) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [anchor_support g color P J built z ha, ite_eq_right (by omega)]
    _ = (k-1) * (width g z + 1) := by rw [Finset.sum_const,anchor_count]; exact Nat.mul_comm _ _

private theorem anchor_and_cores {n m k : ℕ} (g : Graph n m)
    {D : Finset (Cluster (Taxon g k))} (hD : D ⊆ cores g) (h : hierarchy D) :
    hierarchy (D ∪ everyAnchor g) ∧ Disjoint D (everyAnchor g) := by
  classical
  have symm {a b : Cluster (Taxon g k)} (h : compatible a b) : compatible b a := by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hc {a b : Cluster (Taxon g k)} (ha : a ∈ everyAnchor g) (hb : b ∈ D) :
      compatible a b := by
    obtain ⟨z,_,ha'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (hD hb)
    exact anchor_core g z j v
  constructor
  · intro a ha b hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact h _ ha _ hb
    · exact symm (hc hb ha)
    · exact hc ha hb
    · obtain ⟨z,_,ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨w,_,hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb'
      by_cases hz : z = w
      · subst w
        rcases le_total j t with hle | hle
        · exact Or.inr (Or.inl (anchor_mono g z hle))
        · exact Or.inr (Or.inr (anchor_mono g z hle))
      · exact Or.inl ((block_disjoint g hz).mono (anchor_in_block g z j) (anchor_in_block g w t))
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨z,_,hb'⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp (hD ha)
    have hv : (Sum.inl (.inl v) : Taxon g k) ∈ core g v := by simp [core]
    rw [he] at hv
    simp [anchor] at hv

private theorem group_bounds {n m k : ℕ} (g : Graph n m)
    (J : Group n k → Finset (Cluster (Taxon g k))) (z : Group n k)
    (hbound : (J z).card ≤ width g z)
    (hconflict : ∀ a ∈ anchors g z, ∀ b ∈ J z, ¬ compatible a b)
    (C : Finset (Cluster (Taxon g k))) (hc : hierarchy C) :
    let A := C ∩ anchors g z
    let T := C ∩ tails g z
    let B := C ∩ J z
    A.card ≤ width g z + 1 ∧ T.card ≤ width g z ∧ B.card ≤ width g z ∧
      (0 < B.card → A.card = 0) ∧
      (B.card = 0 → 0 < T.card → A.card + T.card ≤ width g z + 1) := by
  classical
  intro A T B
  have hTsub : T ⊆ tails g z := Finset.inter_subset_right
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (Finset.card_le_card (Finset.inter_subset_right :
      A ⊆ anchors g z)).trans_eq (anchor_count g z)
  · calc
      T.card ≤ (tails g z).card := Finset.card_le_card hTsub
      _ ≤ (Finset.Icc 1 (width g z)).card := Finset.card_image_le
      _ = width g z := by rw [Nat.card_Icc]; omega
  · exact (Finset.card_le_card (Finset.inter_subset_right : B ⊆ J z)).trans hbound
  · intro hB
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hB
    obtain ⟨hbc,hbj⟩ := Finset.mem_inter.mp hb
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hac,haz⟩ := Finset.mem_inter.mp ha
    exact hconflict a haz b hbj (hc a hac b hbc)
  · intro _ hT
    let indices := (Finset.Icc 1 (width g z)).filter fun j => tail g z j ∈ T
    have hindex : indices.Nonempty := by
      obtain ⟨t,ht⟩ := Finset.card_pos.mp hT
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hTsub ht)
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,ht⟩⟩
    let j := indices.max' hindex
    obtain ⟨hj_range,hjt⟩ := Finset.mem_filter.mp (Finset.max'_mem _ _ :
      j ∈ indices)
    obtain ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj_range
    have hjc : tail g z j ∈ C := (Finset.mem_inter.mp hjt).1
    have Tsmall : T ⊆ (Finset.Icc 1 j).image (tail g z) := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (hTsub ht)
      have hidx : u ∈ indices := Finset.mem_filter.mpr ⟨hu,ht⟩
      have hle : u ≤ j := Finset.le_max' _ _ hidx
      exact Finset.mem_image.mpr ⟨u,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,hle⟩,rfl⟩
    have Alarge : A ⊆ (Finset.Icc j (width g z)).image (anchor g z) := by
      intro a ha
      obtain ⟨hac,haz⟩ := Finset.mem_inter.mp ha
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp haz
      have ht' : t ≤ width g z := by simpa using (Finset.mem_range.mp ht)
      have hge : j ≤ t := by
        by_contra! hlt
        exact (tail_conflicts g z j t ⟨hjlo,hjhi⟩ ht').mpr hlt
          (hc _ hac _ hjc)
      exact Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨hge,ht'⟩,rfl⟩
    have hT' := (Finset.card_le_card Tsmall).trans (Finset.card_image_le)
    have hA' := (Finset.card_le_card Alarge).trans (Finset.card_image_le)
    rw [Nat.card_Icc] at hT' hA'
    omega

private theorem value_union_le {α : Type} [DecidableEq α] {k : ℕ} (P : Profile α k)
    (A B : Finset (Cluster α)) : value P (A ∪ B) ≤ value P A + value P B := by
  unfold value
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun C => if supportWeight P C = k then 0 else supportWeight P C)
  omega

private theorem value_biUnion_le {α ι : Type} [DecidableEq α] [DecidableEq ι] {k : ℕ}
    (P : Profile α k) (s : Finset ι) (f : ι → Finset (Cluster α)) :
    value P (s.biUnion f) ≤ ∑ z ∈ s, value P (f z) := by
  induction s using Finset.induction_on with
  | empty => simp [value]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (value_union_le P _ _).trans (Nat.add_le_add_left ih _)

/-- Lemma 2: inserting anchors never lowers the score and strictly improves an unnormalized output. -/
theorem normalize {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k) (J : Group n k → Finset (Cluster (Taxon g k)))
    (built : Realization g color P J) (C : Finset (Cluster (Taxon g k)))
    (hc : hierarchy C) (supported : C ⊆ candidates P) :
    hierarchy (normalized g C) ∧ normalized g C ⊆ candidates P ∧
    value P C ≤ value P (normalized g C) ∧
    (C ≠ normalized g C → value P C < value P (normalized g C)) := by
  classical
  let D := C ∩ cores g
  let A := fun z => C ∩ anchors g z
  let T := fun z => C ∩ tails g z
  let B := fun z => C ∩ J z
  let envelope := fun z => (k-1) * (A z).card + (T z).card + (B z).card
  let full := fun z : Group n k => (k-1) * (width g z + 1)
  let defect := fun z => (A z).card < width g z + 1 ∨ 0 < (T z).card ∨ 0 < (B z).card
  have hs : hierarchy D := fun a ha b hb => hc a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  have hDs : D ⊆ cores g := Finset.inter_subset_right
  obtain ⟨hn,hd⟩ := anchor_and_cores g hDs hs
  have hnS : normalized g C ⊆ candidates P := by
    intro a ha
    rw [built.splits]
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hDs ha)
    · obtain ⟨z,hz,haz⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨z,hz,Finset.mem_union_left _ (Finset.mem_union_left _ haz)⟩)
  have hb (z : Group n k) := group_bounds g J z (built.joinsBound z) (fun a ha b hb => built.joinsConflict z a b ha hb) C hc
  have hlocal (z : Group n k) : envelope z ≤ full z ∧ (defect z → envelope z < full z) := by
    obtain ⟨ha,ht,hb,hjoin,htail⟩ := hb z
    exact group_exchange k (width g z) (A z).card (T z).card (B z).card hk ha ht hb hjoin htail
  have hpartition : C \ D ⊆ Finset.univ.biUnion (fun z => A z ∪ T z ∪ B z) := by
    intro a ha
    obtain ⟨hac,han⟩ := Finset.mem_sdiff.mp ha
    have ham := supported hac
    rw [built.splits] at ham
    rcases Finset.mem_union.mp ham with hcore | hf
    · exact (han (Finset.mem_inter.mpr ⟨hac,hcore⟩)).elim
    · obtain ⟨z,hz,hzmem⟩ := Finset.mem_biUnion.mp hf
      apply Finset.mem_biUnion.mpr
      refine ⟨z,hz,?_⟩
      rcases Finset.mem_union.mp hzmem with h | h
      · rcases Finset.mem_union.mp h with ha | ht
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hac,ha⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hac,ht⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hac,h⟩)
  have hlocal_value (z : Group n k) : value P (A z ∪ T z ∪ B z) ≤ envelope z := by
    have hA : value P (A z) = (k-1) * (A z).card := by
      unfold value
      calc
        _ = ∑ _a ∈ A z, (k-1) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [anchor_support g color P J built z (Finset.mem_inter.mp ha).2,
            ite_eq_right (by omega)]
        _ = (k-1) * (A z).card := by rw [Finset.sum_const]; exact Nat.mul_comm _ _
    have hprivate {S : Finset (Cluster (Taxon g k))} (hS : S ⊆ tails g z ∪ J z) :
        value P S = S.card := by
      unfold value
      calc
        _ = ∑ _a ∈ S, 1 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [built.privateSupport z a (hS ha), ite_eq_right (by omega)]
        _ = S.card := by simp
    have hT : value P (T z) = (T z).card :=
      hprivate fun _ ha => Finset.mem_union_left _ (Finset.mem_inter.mp ha).2
    have hB : value P (B z) = (B z).card :=
      hprivate fun _ ha => Finset.mem_union_right _ (Finset.mem_inter.mp ha).2
    have hsplit := (value_union_le P (A z ∪ T z) (B z)).trans
      (Nat.add_le_add_right (value_union_le P (A z) (T z)) _)
    rwa [hA,hT,hB] at hsplit
  have hselected : value P (C \ D) ≤ ∑ z, envelope z := by
    calc
      _ ≤ value P (Finset.univ.biUnion (fun z => A z ∪ T z ∪ B z)) :=
        Finset.sum_le_sum_of_subset hpartition
      _ ≤ ∑ z, value P (A z ∪ T z ∪ B z) := value_biUnion_le P _ _
      _ ≤ _ := Finset.sum_le_sum fun z _ => hlocal_value z
  have hall : ∑ z, full z = anchorBase g k := by
    unfold anchorBase
    rw [Finset.mul_sum]
  have htotal : value P C = value P (C \ D) + value P D :=
    (Finset.sum_sdiff (f := fun a => if supportWeight P a = k then 0 else supportWeight P a)
      (Finset.inter_subset_left : D ⊆ C)).symm
  have hnormalized : value P (normalized g C) = value P D + anchorBase g k := by
    change value P (D ∪ everyAnchor g) = _
    unfold value
    rw [Finset.sum_union hd]
    exact congrArg (fun x => value P D + x) (all_anchors_value g hk color P J built)
  have hsum_le : ∑ z, envelope z ≤ ∑ z, full z :=
    Finset.sum_le_sum fun z _ => (hlocal z).1
  refine ⟨hn,hnS,?_ ,?_⟩
  · rw [htotal,hnormalized,← hall]
    omega
  · intro hnEq
    have hdefect : ∃ z, defect z := by
      by_contra h
      push Not at h
      have hblocks (z : Group n k) : A z = anchors g z ∧ T z = ∅ ∧ B z = ∅ := by
        have hd := h z
        dsimp [defect] at hd
        push Not at hd
        exact ⟨Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          ((anchor_count g z).le.trans (by omega)),Finset.card_eq_zero.mp (by omega),
          Finset.card_eq_zero.mp (by omega)⟩
      apply hnEq
      change C = D ∪ everyAnchor g
      ext a
      constructor
      · intro ha
        by_cases hh : a ∈ D
        · exact Finset.mem_union_left _ hh
        obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp (hpartition (Finset.mem_sdiff.mpr ⟨ha,hh⟩))
        rw [(hblocks z).1,(hblocks z).2.1,(hblocks z).2.2,Finset.union_empty,Finset.union_empty] at hz
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hz⟩)
      · intro ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.inter_subset_left ha
        · obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp ha
          rw [← (hblocks z).1] at hz
          exact Finset.inter_subset_left hz
    obtain ⟨z,hz⟩ := hdefect
    have hstrict : ∑ z, envelope z < ∑ z, full z :=
      Finset.sum_lt_sum (fun w _ => (hlocal w).1) ⟨z,Finset.mem_univ _,(hlocal z).2 hz⟩
    rw [htotal,hnormalized,← hall]
    omega

/-- Theorem 3: the exact asymmetric median value equals the anchor baseline plus independent set. -/
theorem exact_value {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k)
    (J : Group n k → Finset (Cluster (Taxon g k))) (built : Realization g color P J) :
    optimum P = anchorBase g k + independence g ∧
    (∀ C, hierarchy C → C ⊆ candidates P →
      ∃ I, independent g I ∧ value P C ≤ anchorBase g k + I.card) := by
  classical
  have partition_value (D : Finset (Cluster (Taxon g k))) (hD : D ⊆ cores g)
      (hh : hierarchy D) :
      value P (D ∪ everyAnchor g) = anchorBase g k + D.card := by
    have hDcard : value P D = D.card := by
      unfold value
      calc
        _ = ∑ _a ∈ D, 1 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [built.coreSupport a (hD ha),ite_eq_right (by omega)]
        _ = D.card := by simp
    have hdis := (anchor_and_cores g hD hh).2
    calc
      value P (D ∪ everyAnchor g) = value P D + value P (everyAnchor g) :=
        Finset.sum_union hdis
      _ = anchorBase g k + D.card := by
        rw [all_anchors_value g hk color P J built,hDcard,Nat.add_comm]
  have core_candidates : cores g ⊆ candidates P := by
    rw [built.splits]
    exact Finset.subset_union_left
  have witness (C : Finset (Cluster (Taxon g k))) (hc : hierarchy C)
      (hcand : C ⊆ candidates P) :
      ∃ I, independent g I ∧ value P C ≤ anchorBase g k + I.card := by
    let I := Finset.univ.filter (fun v => core g v ∈ C)
    have hI : I.image (core (k := k) g) = C ∩ cores g := by
      ext a
      constructor
      · intro ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv).2,
          Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
      · intro ha
        obtain ⟨hC,hcore⟩ := Finset.mem_inter.mp ha
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hcore
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩,rfl⟩
    obtain ⟨hcard,hsub,hiff⟩ := core_family (k := k) g I
    have hhier : hierarchy (I.image (core (k := k) g)) := by
      rw [hI]
      exact fun a ha b hb => hc a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
    have hvalue := (normalize g hk color P J built C hc hcand).2.2.1
    have hp := partition_value _ hsub hhier
    rw [hI] at hp hcard
    change value P C ≤ value P ((C ∩ cores g) ∪ everyAnchor g) at hvalue
    rw [hp,hcard] at hvalue
    exact ⟨I,hiff.mp hhier,hvalue⟩
  refine ⟨?_,witness⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro C hc
    obtain ⟨hC,hier⟩ := Finset.mem_filter.mp hc
    obtain ⟨I,hi,hval⟩ := witness C hier (Finset.mem_powerset.mp hC)
    have hi' : I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (independent g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact hval.trans (Nat.add_le_add_left (Finset.le_sup (f := Finset.card) hi') _)
  · let choices := (Finset.univ : Finset (Finset (Fin n))).filter (independent g)
    have hne : choices.Nonempty := ⟨∅,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [independent]⟩⟩
    obtain ⟨I,hI,hcard⟩ := Finset.exists_mem_eq_sup choices hne Finset.card
    have hi : independent g I := (Finset.mem_filter.mp hI).2
    let D := I.image (core (k := k) g)
    obtain ⟨hdcard,hdsub,hdiff⟩ := core_family (k := k) g I
    have hdH : hierarchy D := hdiff.mpr hi
    have hdC := hdsub.trans core_candidates
    have hnorm := normalize g hk color P J built D hdH hdC
    have hnorm_eq : normalized g D = D ∪ everyAnchor g := by
      unfold normalized
      rw [Finset.inter_eq_left.mpr hdsub]
    have hmem : normalized g D ∈ ((candidates P).powerset).filter hierarchy :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hnorm.2.1, hnorm.1⟩
    have hscore : value P (normalized g D) ≤ optimum P := Finset.le_sup hmem
    rw [hnorm_eq,partition_value D hdsub hdH,hdcard] at hscore
    exact (congrArg (fun x => anchorBase g k + x) hcard) ▸ hscore

end BinaryMedian
