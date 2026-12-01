module
public import PendantKernel.ClassMap
@[expose] public section
namespace PendantKernel

theorem project_in_V (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (x : Nat) (hx : x ∈ V) : project groups x ∈ V :=
  partition_group_subset V Q groups good _ (classOf_spec V Q groups good x hx).1
    (project_mem V Q groups good x hx)

theorem projected_pair (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (q : Finset Nat)
    (hq : q ∈ V.powersetCard 4) (inj : Set.InjOn (project groups) q)
    (a b : Nat) (hab : a ≠ b) (pairQ : Q q = {a,b}) :
    same Q (q.image (project groups)) (project groups a) (project groups b) := by
  classical
  have w := wf q hq
  have ha : a ∈ q := w.1 (by rw [pairQ]; simp)
  have hb : b ∈ q := w.1 (by rw [pairQ]; simp)
  obtain ⟨c,d,nd,heq⟩ := quartet_complete_pair q (Finset.mem_powersetCard.mp hq).2 a b ha hb hab
  let x : Fin 4 → Nat := ![a,b,c,d]
  let blocks : Fin 4 → Finset Nat := fun i => classOf groups (x i)
  let y : Fin 4 → Nat := fun i => project groups (x i)
  have xq (i : Fin 4) : x i ∈ q := by fin_cases i <;> simp [x,heq]
  have xV (i : Fin 4) : x i ∈ V := (Finset.mem_powersetCard.mp hq).1 (xq i)
  have xinj : Function.Injective x := by
    intro i j hij
    have neqs := nd
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      not_or,true_and] at neqs
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have member (i : Fin 4) : blocks i ∈ groups := (classOf_spec V Q groups good (x i) (xV i)).1
  have sep (i j : Fin 4) (hne : i ≠ j) : Disjoint (blocks i) (blocks j) := by
    apply good.2.2 _ (member i) _ (member j)
    intro heq
    have hproj : project groups (x i) = project groups (x j) := congrArg rep heq
    exact hne (xinj (inj (xq i) (xq j) hproj))
  have oldPair : same Q {x 0,x 1,x 2,x 3} (x 0) (x 1) := by
    change same Q {a,b,c,d} a b
    rw [← heq]
    simp [same,pairQ]
  have transported := (uniform_transport V Q wf blocks
    (fun i => partition_group_subset V Q groups good _ (member i)) sep
    (fun i => partition_uniform V Q groups good _ (member i)) x y
    (fun i => (classOf_spec V Q groups good (x i) (xV i)).2)
    (fun i => project_mem V Q groups good (x i) (xV i))).mp oldPair
  change same Q {project groups a,project groups b,project groups c,project groups d}
    (project groups a) (project groups b) at transported
  simpa only [heq,Finset.image_insert,Finset.image_singleton] using transported

theorem apart_complement (T : Tree) (q s : Finset Nat) (sub : s ⊆ q) :
    apart T q (q\s) = apart T q s := by
  rw [apart_eq_side,apart_eq_side,complement_twice q s sub]
  exact Bool.or_comm _ _

theorem projected_preference (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (U : Tree)
    (q : Finset Nat) (hq : q ∈ V.powersetCard 4) (inj : Set.InjOn (project groups) q) :
    apart U (q.image (project groups)) ((Q q).image (project groups)) =
      apart U (q.image (project groups)) (Q (q.image (project groups))) := by
  have w := wf q hq
  have hqcard := (Finset.mem_powersetCard.mp hq).2
  have hqsub := (Finset.mem_powersetCard.mp hq).1
  obtain ⟨a,b,hab,pairQ⟩ := Finset.card_eq_two.mp w.2
  have ha : a ∈ q := w.1 (by rw [pairQ]; simp)
  have hb : b ∈ q := w.1 (by rw [pairQ]; simp)
  have fab : project groups a ≠ project groups b := fun h => hab (inj ha hb h)
  let q' := q.image (project groups)
  have q'card : q'.card = 4 := by rw [Finset.card_image_of_injOn inj]; exact hqcard
  have q'sub : q' ⊆ V := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact project_in_V V Q groups good x (hqsub hx)
  have w' := wf q' (Finset.mem_powersetCard.mpr ⟨q'sub,q'card⟩)
  have imageQ : (Q q).image (project groups) = {project groups a,project groups b} := by
    rw [pairQ]; simp
  have fain : project groups a ∈ q' := Finset.mem_image_of_mem _ ha
  have fbin : project groups b ∈ q' := Finset.mem_image_of_mem _ hb
  have same' := projected_pair V Q groups wf good q hq inj a b hab pairQ
  rcases (same_pair_iff q' (Q q') q'card w'.2 w'.1 _ _ fain fbin fab).mp same' with heq | heq
  · rw [imageQ,heq]
  · rw [imageQ,heq]
    exact (apart_complement U q' _ (by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨fain,fbin⟩)).symm

theorem transversal_apart (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (roots : Nat → Tree) (U : Tree)
    (input : valid (groups.image rep) U) (inner : ∀ g ∈ groups, valid g (roots (rep g)))
    (q : Finset Nat) (hq : q ∈ V.powersetCard 4) (inj : Set.InjOn (project groups) q) :
    apart (graft roots U) q (Q q) =
      apart U (q.image (project groups)) (Q (q.image (project groups))) := by
  have w := wf q hq
  have hqcard := (Finset.mem_powersetCard.mp hq).2
  have hqsub := (Finset.mem_powersetCard.mp hq).1
  rw [apart_graft_injective roots U q (Q q) hqcard w.2 w.1 (project groups)
    (partition_aligned V Q groups good roots U input inner q hqsub) inj]
  exact projected_preference V Q groups wf good U q hq inj

theorem repeated_apart (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (roots : Nat → Tree) (U : Tree)
    (input : valid (groups.image rep) U)
    (inner : ∀ g ∈ groups, valid g (roots (rep g)) ∧
      (g.card = 1 ∨ Certified V g Q (roots (rep g))))
    (q : Finset Nat) (hq : q ∈ V.powersetCard 4) (notinj : ¬Set.InjOn (project groups) q) :
    apart (graft roots U) q (Q q) = true := by
  obtain ⟨g,hg,many⟩ := repeated_of_noninjective V Q groups good q
    (Finset.mem_powersetCard.mp hq).1 notinj
  rcases (inner g hg).2 with one | cert
  · have h : (q ∩ g).card ≤ g.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · apply certified_repeated V g Q (roots (rep g)) (graft roots U) wf cert
    · intro C hC
      apply clades_graft_inner roots U (rep g)
      · have hr : rep g ∈ (leaves U).toFinset := by rw [input.2]; exact Finset.mem_image_of_mem rep hg
        simpa using hr
      · exact hC
    · exact hq
    · exact many

end PendantKernel
