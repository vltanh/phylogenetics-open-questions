module
public import QuartetApprox.AnchorGroups
public import QuartetApprox.Bounds
@[expose] public section
namespace QuartetApprox

/-- An anchor-free prefix cannot pass the first anchored block. -/
theorem free_prefix_bound (A : Finset Nat) (blocks : List (List Nat)) (w : Nat)
    (bounds : ∀ block∈blocks, block.length≤w ∧ ∃ x∈block, x∈A)
    (xs : List Nat) (hprefix : xs <+: blocks.flatten) (free : ∀ x∈xs, x∉A) : xs.length≤w := by
  cases blocks with
  | nil =>
    have hx : xs.length≤0 := hprefix.length_le
    omega
  | cons block rest =>
    have hb := bounds block (by simp)
    by_cases hlen : xs.length≤block.length
    · exact hlen.trans hb.1
    · have hbp : block <+: xs := List.prefix_of_prefix_length_le
        (List.prefix_append block rest.flatten) hprefix (by omega)
      obtain ⟨x,hx,hA⟩ := hb.2
      exact False.elim (free x (hbp.sublist.subset hx) hA)

/-- One anchor in each consecutive block of size at most w bounds every
anchor-free DFS run by two block lengths. -/
theorem blocks_gap_bound (A : Finset Nat) (blocks : List (List Nat)) (w : Nat)
    (bounds : ∀ block∈blocks, block.length≤w ∧ ∃ x∈block, x∈A) :
    AnchorGapBound A blocks.flatten (2*w) := by
  induction blocks with
  | nil =>
    intro pre mid post h free
    have hl := congrArg List.length h
    simp only [List.flatten_nil,List.length_nil,List.length_append] at hl
    omega
  | cons block rest ih =>
    have hb := bounds block (by simp)
    have hrest := ih (fun b h => bounds b (by simp [h]))
    intro pre mid post h free
    have hin : mid <:+: block++rest.flatten := ⟨pre,post,h.symm⟩
    rcases List.infix_append_iff.mp hin with hh | ht | ⟨a,b,heq,ha,hbprefix⟩
    · have hm := hh.length_le
      omega
    · obtain ⟨p,s,hs⟩ := ht
      exact hrest p mid s hs.symm free
    · have hafree : ∀ x∈a, x∉A := by
        intro x hx
        apply free x
        rw [heq]
        exact List.mem_append_left _ hx
      have hbfree : ∀ x∈b, x∉A := by
        intro x hx
        apply free x
        rw [heq]
        exact List.mem_append_right _ hx
      have hal := ha.length_le
      have hbl := free_prefix_bound A rest w (fun b h => bounds b (by simp [h])) b hbprefix hbfree
      rw [heq,List.length_append]
      omega

def blockSizes (m b : Nat) : List Nat :=
  List.replicate (m%b) (m/b+1) ++ List.replicate (b-m%b) (m/b)

theorem blockSizes_length (m b : Nat) (hb : 0<b) : (blockSizes m b).length=b := by
  have hr := (Nat.mod_lt m hb).le
  simp [blockSizes,Nat.add_sub_of_le hr]

theorem blockSizes_sum (m b : Nat) (hb : 0<b) : (blockSizes m b).sum=m := by
  have hr := (Nat.mod_lt m hb).le
  have hd := Nat.div_add_mod' m b
  have hc : (b-m%b)*(m/b)+(m%b)*(m/b)=b*(m/b) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hr]
  simp only [blockSizes,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  nlinarith

theorem blockSize_bounds (m b size : Nat) (hb : 0<b) (h : size∈blockSizes m b) :
    m/b≤ size ∧ size≤(m+b-1)/b := by
  have hd := Nat.div_add_mod' m b
  simp only [blockSizes,List.mem_append,List.mem_replicate] at h
  rcases h with ⟨hr,heq⟩ | ⟨hr,heq⟩
  · subst size
    refine ⟨by omega,?_⟩
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · subst size
    refine ⟨le_rfl,?_⟩
    apply (Nat.le_div_iff_mul_le hb).mpr
    omega

/-- A balanced consecutive partition in the actual DFS leaf order. -/
structure LeafBlocks (xs : List Nat) (b q w : Nat) where
  blocks : Fin b → List Nat
  flatten : (List.ofFn blocks).flatten=xs
  lower : ∀ i, q≤(blocks i).length
  upper : ∀ i, (blocks i).length≤w

/-- The paper's floor/ceiling block partition, before sampling. -/
def balancedPartition (xs : List Nat) (b : Nat) (hb : 0<b) :
    LeafBlocks xs b (xs.length/b) ((xs.length+b-1)/b) := by
  let sizes := blockSizes xs.length b
  let bs := sizes.splitLengths xs
  have hsz : sizes.sum=xs.length := blockSizes_sum _ _ hb
  have hlen : bs.length=b := by simp [bs,sizes,blockSizes_length _ _ hb]
  let blocks := fun i : Fin b => bs[i.val]'(by rw [hlen]; exact i.isLt)
  have hof : List.ofFn blocks=bs := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro i hi hj
      simp [blocks]
  have hmap : bs.map List.length=sizes := List.map_splitLengths_length xs sizes hsz.le
  have bounds (i : Fin b) : xs.length/b≤(blocks i).length ∧
      (blocks i).length≤(xs.length+b-1)/b := by
    have hm : (blocks i).length∈sizes := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨blocks i, by dsimp [blocks]; exact List.getElem_mem _,rfl⟩
    exact blockSize_bounds xs.length b (blocks i).length hb hm
  refine ⟨blocks,?_,fun i => (bounds i).1,fun i => (bounds i).2⟩
  rw [hof]
  exact List.flatten_splitLengths xs sizes hsz.ge

namespace LeafBlocks

variable {xs : List Nat} {b q w : Nat}

def slot (P : LeafBlocks xs b q w) (i : Fin b) (j : Fin q) : Nat :=
  (P.blocks i)[j.val]'(lt_of_lt_of_le j.isLt (P.lower i))

theorem slot_mem (P : LeafBlocks xs b q w) (i : Fin b) (j : Fin q) :
    P.slot i j∈P.blocks i := List.getElem_mem _

theorem slot_mem_all (P : LeafBlocks xs b q w) (i : Fin b) (j : Fin q) :
    P.slot i j∈xs := by
  have h : P.slot i j∈(List.ofFn P.blocks).flatten :=
    List.mem_flatten.mpr ⟨P.blocks i,List.mem_ofFn.mpr ⟨i,rfl⟩,P.slot_mem i j⟩
  simpa only [P.flatten] using h

def sample (P : LeafBlocks xs b q w) (f : Fin b → Fin q) : Finset Nat :=
  Finset.univ.image (fun i => P.slot i (f i))

theorem selected_mem (P : LeafBlocks xs b q w) (f : Fin b → Fin q) (i : Fin b) :
    P.slot i (f i)∈P.sample f := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem sample_mem_all (P : LeafBlocks xs b q w) (f : Fin b → Fin q)
    (x : Nat) (hx : x∈P.sample f) : x∈xs := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact P.slot_mem_all i (f i)

/-- Every product sample selects an anchor in each consecutive block. -/
theorem sample_gap_bound (P : LeafBlocks xs b q w) (f : Fin b → Fin q) :
    AnchorGapBound (P.sample f) xs (2*w) := by
  have h := blocks_gap_bound (P.sample f) (List.ofFn P.blocks) w (by
    intro block hblock
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hblock
    exact ⟨P.upper i,P.slot i (f i),P.slot_mem i (f i),P.selected_mem f i⟩)
  simpa only [P.flatten] using h

/-- Distinct block slots have distinct labels in a genuine DFS leaf list. -/
theorem slot_injective (P : LeafBlocks xs b q w) (unique : xs.Nodup) :
    Function.Injective (fun ij : Fin b × Fin q => P.slot ij.1 ij.2) := by
  have hn : (List.ofFn P.blocks).flatten.Nodup := by rw [P.flatten]; exact unique
  have hparts := List.nodup_flatten.mp hn
  have hpairs := List.pairwise_ofFn.mp hparts.2
  rintro ⟨i,j⟩ ⟨i',j'⟩ heq
  by_cases hi : i=i'
  · subst i'
    have hblock := hparts.1 (P.blocks i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hj : j.val=j'.val := hblock.getElem_inj.mp heq
    exact Prod.ext rfl (Fin.ext hj)
  · have hival : i.val≠i'.val := fun h => hi (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hival with hlt | hgt
    · have hd := hpairs (i:=i) (j:=i') hlt
      exact False.elim ((List.disjoint_iff_ne.mp hd _ (P.slot_mem i j) _ (P.slot_mem i' j')) heq)
    · have hd := hpairs (i:=i') (j:=i) hgt
      exact False.elim ((List.disjoint_iff_ne.mp hd _ (P.slot_mem i' j') _ (P.slot_mem i j)) heq.symm)

/-- One selected label per block gives exactly b anchors. -/
theorem sample_card (P : LeafBlocks xs b q w) (unique : xs.Nodup) (f : Fin b → Fin q) :
    (P.sample f).card=b := by
  have hinj : Function.Injective (fun i : Fin b => P.slot i (f i)) := by
    intro i j h
    have hp : (i,f i)=(j,f j) := P.slot_injective unique h
    exact congrArg Prod.fst hp
  rw [sample,Finset.card_image_of_injective _ hinj]
  simp

/-- A sampled occurrence of a fixed slot pins exactly its own coordinate. -/
theorem slot_selected_iff (P : LeafBlocks xs b q w) (unique : xs.Nodup)
    (f : Fin b → Fin q) (i : Fin b) (j : Fin q) :
    P.slot i j∈P.sample f ↔ f i=j := by
  constructor
  · intro h
    obtain ⟨k,hk,heq⟩ := Finset.mem_image.mp h
    have hp : (k,f k)=(i,j) := P.slot_injective unique heq
    have hki : k=i := congrArg Prod.fst hp
    have hfj : f k=j := congrArg Prod.snd hp
    simpa [hki] using hfj
  · intro h
    rw [← h]
    exact P.selected_mem f i

/-- The source pair-pinning count applied to actual labeled product samples. -/
theorem pair_selected_count (P : LeafBlocks xs b q w) (unique : xs.Nodup)
    (hb : 2≤b) (x y : Nat) (different : x≠y) :
    q^2*(Finset.univ.filter (fun f : Fin b → Fin q => x∈P.sample f ∧ y∈P.sample f)).card≤q^b := by
  classical
  let F := Finset.univ.filter (fun f : Fin b → Fin q => x∈P.sample f ∧ y∈P.sample f)
  change q^2*F.card≤q^b
  by_cases hn : F.Nonempty
  · obtain ⟨f0,hf0⟩ := hn
    have hm := (Finset.mem_filter.mp hf0).2
    obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hm.1
    obtain ⟨j,hj,hjy⟩ := Finset.mem_image.mp hm.2
    have hij : i≠j := by
      intro h
      subst j
      exact different (hix.symm.trans hjy)
    have hF : F=Finset.univ.filter (fun f : Fin b → Fin q => f i=f0 i ∧ f j=f0 j) := by
      ext f
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [← hix,← hjy,P.slot_selected_iff unique f i (f0 i),P.slot_selected_iff unique f j (f0 j)]
    rw [hF,pair_samples b q i j hij (f0 i) (f0 j),← pow_add]
    have he : 2+(b-2)=b := by omega
    rw [he]
  · have hF : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hF]

end LeafBlocks
def sampleAnchors (t : Tree Nat) (b : Nat) (hb : 0<b)
    (f : Fin b → Fin ((labels t).length/b)) : Finset Nat :=
  (balancedPartition (labels t) b hb).sample f

/-- Every actual product sample gives a b-anchor backbone with the source's
four-ceiling attachment bound, before minimizing the prediction error. -/
theorem sampled_backbone_geometry (m b : Nat) (hb : 0<b) (t : Tree Nat)
    (valid : onLabels m t) (f : Fin b → Fin ((labels t).length/b)) :
    let A := sampleAnchors t b hb f
    A⊆Finset.range m ∧ A.card=b ∧ ∃ B : Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      ∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤4*((m+b-1)/b) := by
  let P := balancedPartition (labels t) b hb
  let A := P.sample f
  have hlen : (labels t).length=m := by simpa using valid.length_eq
  have hn := nodup_onLabels m t valid
  have hsub : A⊆Finset.range m := by
    intro x hx
    have hm := P.sample_mem_all f x hx
    have hmr := valid.mem_iff.mp hm
    simpa using hmr
  have hcard : A.card=b := P.sample_card hn f
  have hnonempty : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hb)
  obtain ⟨B,hB,hclade,hnd⟩ := backbone_restriction m t valid A hsub hnonempty
  refine ⟨hsub,hcard,B,hB,?_⟩
  intro e he
  have gaps := P.sample_gap_bound f
  have hw' : 2*(((labels t).length+b-1)/b)=2*((m+b-1)/b) := by rw [hlen]
  change AnchorGapBound A (labels t) (2*(((labels t).length+b-1)/b)) at gaps
  rw [hw'] at gaps
  have h := attachment_groups_bound A t B (2*((m+b-1)/b)) hn hB gaps e he
  rw [attachmentGroup,clade_onLabels m t valid] at h
  change ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card≤4*((m+b-1)/b)
  omega

end QuartetApprox
