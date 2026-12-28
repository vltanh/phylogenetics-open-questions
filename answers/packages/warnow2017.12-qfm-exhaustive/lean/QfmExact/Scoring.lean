module

public import QfmExact.Refinement

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

def unitScore (t : Tree) (A W : Side) : ℤ :=
  if A ∩ W ∈ (treeQuartet t W).pairs then 1 else if (A ∩ W).card = 2 then -1 else 0

theorem score_sum (t : Tree) (m : ℕ → ℕ) (A : Side) :
    (Input.ofTree t m).score A =
      ∑ W ∈ t.taxa.powersetCard 4, ((W.prod m : ℕ) : ℤ) * unitScore t A W := by
  let f (q : Quartet) := decide (A ∩ q.support ∈ q.pairs)
  let g (q : Quartet) := decide ((A ∩ q.support).card = 2) && !(f q)
  have hs := (tally_test (Input.ofTree t m) f).symm
  have hv := (tally_test (Input.ofTree t m) g).symm
  change (Input.ofTree t m).satisfied A = _ at hs
  change (Input.ofTree t m).violated A = _ at hv
  rw [Input.score,hs,hv,tally_tree,tally_tree]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro V _
  simp only [f,g, show (treeQuartet t V).support = V from rfl, unitScore]
  by_cases s : A ∩ V ∈ (treeQuartet t V).pairs <;> by_cases c : (A ∩ V).card = 2 <;>
    simp [s,c]

theorem pair_reverse (hw : W ⊆ t.taxa) (four : W.card = 4)
    (p : C ∈ (treeQuartet t W).pairs) :
    W \ C ∈ (treeQuartet t W).pairs := by
  obtain ⟨⟨B,hb,rfl⟩,k⟩ := (treePair _ _ _).mp p
  refine (treePair _ _ _).mpr ⟨⟨_,Tree.reverse hb,?_⟩,?_⟩
  · ext i
    have h : i ∈ W → i ∈ t.taxa := fun e => hw e
    simp
    grind
  rw [card_sdiff_of_subset inter_subset_right,k,four]

theorem unit_reverse (hw : W ⊆ t.taxa) (four : W.card = 4) (A : Side) :
    unitScore t (t.taxa \ A) W = unitScore t A W := by
  have h : (t.taxa \ A) ∩ W = W \ (A ∩ W) := by
    ext i
    have k : i ∈ W → i ∈ t.taxa := fun e => hw e
    simp
    grind
  have p : W \ (A ∩ W) ∈ (treeQuartet t W).pairs ↔ A ∩ W ∈ (treeQuartet t W).pairs := by
    refine ⟨fun e => ?_,pair_reverse hw four⟩
    simpa only [Finset.sdiff_sdiff_eq_self inter_subset_right] using pair_reverse hw four e
  have c : (W \ (A ∩ W)).card = 2 ↔ (A ∩ W).card = 2 := by
    rw [card_sdiff_of_subset inter_subset_right,four]; omega
  simp only [unitScore,h,p,c]

theorem score_reverse (t : Tree) (m : ℕ → ℕ) (A : Side) :
    (Input.ofTree t m).score (t.taxa \ A) = (Input.ofTree t m).score A := by
  rw [score_sum,score_sum]
  refine sum_congr rfl ?_
  intro W hw
  obtain ⟨s,c⟩ := mem_powersetCard.mp hw
  rw [unit_reverse s c]

theorem edge_unit (edge : C ∈ t.splits) (W : Side) :
    0 ≤ unitScore t C W ∧ ((C ∩ W).card = 2 → unitScore t C W = 1) := by
  have h : C ∩ W ∈ (treeQuartet t W).pairs ↔ (C ∩ W).card = 2 :=
    ⟨fun p => ((treePair _ _ _).mp p).2,
     fun p => (treePair _ _ _).mpr ⟨⟨C,edge,rfl⟩,p⟩⟩
  by_cases c : (C ∩ W).card = 2 <;> simp [unitScore,h,c]

theorem score_miss (t : Tree) (sz : A.card = 2) (miss : ¬ A ⊆ W) :
    unitScore t A W = 0 := by
  have h : (A ∩ W).card ≠ 2 := by
    intro c
    exact miss (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)))
  have k : A ∩ W ∉ (treeQuartet t W).pairs := fun p => h ((treePair _ _ _).mp p).2
  simp [unitScore,h,k]

theorem unit_ge (t : Tree) (A W : Side) : -1 ≤ unitScore t A W := by
  unfold unitScore
  split_ifs <;> norm_num

theorem supported_pair (hw : W ⊆ t.taxa) (four : W.card = 4) (i : ℕ) :
    ∃ C ∈ (treeQuartet t W).pairs, i ∉ C ∧ C ⊆ W ∧ C.card = 2 := by
  obtain ⟨u,hu,he⟩ := Tree.induced hw (by omega)
  have uc : u.taxa.card = 4 := by rwa [hu]
  obtain ⟨C,hc,le,ge⟩ := u.edgeExists (by omega)
  rw [card_sdiff_of_subset (side_sub hc)] at ge
  have k : C.card = 2 := by omega
  have sub := side_sub hc
  rw [hu] at sub
  rw [he] at hc
  have pc := (treePair C t W).mpr ⟨(mem_projected.mp hc).1,k⟩
  by_cases h : i ∈ C
  · exact ⟨_,pair_reverse hw four pc,fun e => (mem_sdiff.mp e).2 h,
       sdiff_subset,by rw [card_sdiff_of_subset sub,four,k]⟩
  exact ⟨C,pc,h,sub,k⟩

end QfmExact
