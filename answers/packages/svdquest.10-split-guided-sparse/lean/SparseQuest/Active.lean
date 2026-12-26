module
public import SparseQuest.Maximal

@[expose] public noncomputable section
namespace SparseQuest

private lemma increment {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    (inV : r ∈ V) (enough : 4 ≤ V.card) (T K U : Finset (Split α))
    (binary : BinarySystem V r T) (common : K ⊆ U)
    (valid : ∀ A ∈ U, ValidSplit V r A)
    (agree : ∀ A ∈ K, ∀ B ∈ U, ¬ Conflict A B) :
    (K \ T).card ≤ (T \ U).card := by
  have sub : T ∩ U ∪ (K \ T) ⊆ U :=
    Finset.union_subset Finset.inter_subset_right (Finset.sdiff_subset.trans common)
  have compat : CompatibleSet (T ∩ U ∪ (K \ T)) := by
    intro A ha B hb cross
    rcases Finset.mem_union.mp ha with a | a
    · rcases Finset.mem_union.mp hb with b | b
      · exact binary.2.1 A (Finset.mem_inter.mp a).1 B (Finset.mem_inter.mp b).1 cross
      · exact agree B (Finset.mem_sdiff.mp b).1 A (sub ha)
          ⟨cross.2.1, cross.1, by rw [Finset.inter_comm]; exact cross.2.2⟩
    · exact agree A (Finset.mem_sdiff.mp a).1 B (sub hb) cross
  have bound := compatibleCard V r _ inV enough compat (fun A ha => valid A (sub ha))
  have disjoint : Disjoint (T ∩ U) (K \ T) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_left
  rw [Finset.card_union_of_disjoint disjoint, ← binary.2.2] at bound
  have eq := Finset.card_sdiff_add_card_inter T U
  omega

private lemma hajnal {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    (X.filter fun A => ∀ T ∈ F, A ∈ T).card + (F.biUnion id).card ≥ 2 * (V.card - 3) := by
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton T =>
    obtain ⟨tree, allowed⟩ := feasible T (Finset.mem_singleton_self _)
    have common : (X.filter fun A => ∀ U ∈ ({T} : Finset _), A ∈ U) = T := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq]
      exact and_iff_right_of_imp (fun h => allowed h)
    rw [common, Finset.singleton_biUnion, id, tree.2.2]
    omega
  | cons T G fresh inhabited ih =>
    rw [Finset.cons_eq_insert] at feasible ⊢
    let K := X.filter fun A => ∀ S ∈ G, A ∈ S
    let U := G.biUnion id
    have old (S : Finset (Split α)) (hs : S ∈ G) := feasible S (Finset.mem_insert_of_mem hs)
    have prev : K.card + U.card ≥ 2 * (V.card - 3) := ih old
    have sub : K ⊆ U := by
      intro A ha
      obtain ⟨S, hs⟩ := inhabited
      exact Finset.mem_biUnion.mpr ⟨S, hs, (Finset.mem_filter.mp ha).2 S hs⟩
    have valid (A : Split α) (ha : A ∈ U) : ValidSplit V r A := by
      obtain ⟨S, hs, mem⟩ := Finset.mem_biUnion.mp ha
      exact (old S hs).1.1 A mem
    have agree (A : Split α) (ha : A ∈ K) (B : Split α) (hb : B ∈ U) : ¬ Conflict A B := by
      obtain ⟨S, hs, mem⟩ := Finset.mem_biUnion.mp hb
      exact (old S hs).1.2.1 A ((Finset.mem_filter.mp ha).2 S hs) B mem
    have delta := increment inV enough T K U (feasible T (Finset.mem_insert_self _ _)).1
      sub valid agree
    have inter : (X.filter fun A => ∀ S ∈ insert T G, A ∈ S) = K ∩ T := by
      ext A
      simp [K, and_left_comm, and_comm]
    rw [inter, Finset.biUnion_insert, id]
    change (K ∩ T).card + (T ∪ U).card ≥ _
    have loss := Finset.card_sdiff_add_card_inter K T
    have gain := Finset.card_sdiff_add_card_inter T U
    have total := Finset.card_union_add_card_inter T U
    omega

theorem activeBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    let K := X.filter fun A => ∀ T ∈ F, A ∈ T
    let U := F.biUnion id
    K.card + U.card ≥ 2 * (V.card - 3) ∧ (U \ K).card ≤ 2 * (X.card - (V.card - 3)) := by
  intro K U
  have bound : K.card + U.card ≥ 2 * (V.card - 3) :=
    hajnal V r X F inV enough nonempty feasible
  have sub : U ⊆ X := Finset.biUnion_subset.mpr fun T h => (feasible T h).2
  have common : K ⊆ U := by
    intro A ha
    obtain ⟨T, ht⟩ := nonempty
    exact Finset.mem_biUnion.mpr ⟨T, ht, (Finset.mem_filter.mp ha).2 T ht⟩
  have atMost := Finset.card_le_card sub
  exact ⟨bound, by rw [Finset.card_sdiff_of_subset common]; omega⟩

end SparseQuest
