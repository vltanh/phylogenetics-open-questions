module

public import TripletMax.CombDefs
public import TripletMax.Guard
public import TripletMax.DupFull

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}
variable {E : Edges} {L : List ℕ} {x y b : ℕ}

theorem fill_comb (X : Clade) (a : Caterpillar g) : Caterpillar (fill X g) := by
  have sp (L : List ℕ) : Caterpillar (spine g L) := by
    induction L with
    | nil => exact a
    | cons u _ ih => exact ⟨ih,trivial,Or.inr ⟨u,rfl⟩⟩
  exact sp _

theorem branch_comb (X : Clade) (e : ℕ × ℕ) (z : ℕ) : Caterpillar (branchGene X e z) := by
  exact fill_comb _ ⟨⟨trivial,trivial,Or.inl ⟨e.1,rfl⟩⟩,trivial,Or.inr ⟨z,rfl⟩⟩

theorem pair_comb (X : Clade) (x y : ℕ) : Caterpillar (pairGene X x y) := by
  exact fill_comb _ ⟨trivial,trivial,Or.inl ⟨x,rfl⟩⟩

theorem comb_family {P : Family} (non : P ≠ []) (ok : ∀ t ∈ P, On X t ∧ Caterpillar t) :
    CombFamily X P := by
  refine ⟨Subset.antisymm ((species_subset _ _).mpr (fun _ k => (ok _ k).1.2.subset)) ?_,ok⟩
  obtain ⟨t,ts,rfl⟩ := List.exists_cons_of_ne_nil non
  have v := (ok t (by simp)).1.2
  change X ⊆ leaves t ∪ species ts
  rw [v]
  exact subset_union_left

/-- `thm:dup` The cut profile comprises complete caterpillar gene trees. -/
theorem duplicate_combs (V : Clade) (E : Edges) (g : GraphOn V E) (non : E ≠ []) :
    CombFamily (universeOf V E) (dupInput V E) := by
  apply comb_family (by simpa [dupInput])
  intro t h
  refine ⟨dup_profile g _ h,?_⟩
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact branch_comb _ _ _

/-- `thm:cover` The guarded profile comprises complete caterpillar gene trees. -/
theorem guarded_combs (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (g : GraphOn V E)
    (b : ℕ) : CombFamily (insert z V) (guarded (insert z V) E z x y b) := by
  apply comb_family (by simp [guarded,repeatCount])
  intro t h
  refine ⟨guarded_profile s a d g b _ h,?_⟩
  simp only [guarded,List.mem_append,List.mem_map,List.mem_replicate] at h
  rcases h with ((⟨e,_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
  · exact branch_comb _ _ _
  · exact pair_comb _ _ _
  · exact pair_comb _ _ _

theorem singleton_tree (ht : WellFormed t) (h : (leaves t).card = 1) : ∃ x, t = .leaf x := by
  cases t with
  | leaf x => exact ⟨x,rfl⟩
  | fork l r =>
    rw [fork_sizes ht.2.2] at h
    have a := card_pos.mpr (leaves_live l)
    have c := card_pos.mpr (leaves_live r)
    omega

/-- `lem:order` Equality characterizes caterpillars. -/
theorem optimal_comb (ht : WellFormed t) :
    depthSum t = peak (leaves t).card ↔ Caterpillar t := by
  induction t with
  | leaf x => simp [depthSum,leaves,peak,depth,lca,Caterpillar]
  | fork l r il ir =>
    obtain ⟨hl,hr,d⟩ := ht
    have a := card_pos.mpr (leaves_live l)
    have c := card_pos.mpr (leaves_live r)
    rw [depth_join d,fork_sizes d,peak_split a c,Caterpillar,← il hl,← ir hr]
    have al := (depth_order hl).1
    have ar := (depth_order hr).1
    constructor
    · intro eq
      have zero : ((leaves l).card-1)*((leaves r).card-1) = 0 := by omega
      refine ⟨by omega,by omega,?_⟩
      rcases Nat.mul_eq_zero.mp zero with h|h
      · exact Or.inl (singleton_tree hl (by omega))
      · exact Or.inr (singleton_tree hr (by omega))
    · rintro ⟨u,v,⟨x,rfl⟩|⟨x,rfl⟩⟩ <;> simp [u,v,leaves]

/-- `thm:cover` The threshold equivalence holds with caterpillar candidates. -/
theorem comb_decision (V : Clade) (E : Edges) (z x y : ℕ)
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y) (g : GraphOn V E)
    (c : Goal) (hc : MainCost c) (k : ℕ) (cap : k ≤ E.length*(insert z V).card) :
    let X := insert z V
    let b := dupWeight c
    let P := guarded X E z x y b
    (∃ t, On X t ∧ Caterpillar t ∧ benchmark E.length X.card b ≤
      total c t P + debit c P + k) ↔ EarlyCover V E k := by
  have full := complete_decision V E z x y s a d neq g c hc k cap
  dsimp only at full ⊢
  rw [← full]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨ok,dc⟩ : c ≠ .RF ∧ dcWeight c = 1 := by
    rcases hc with rfl|rfl|rfl <;> decide
  rw [reconciliation_identity _ _ _ ht.1 ok,dc] at h
  apply (optimal_comb ht.1).mp
  rw [ht.2]
  exact (require_order s a d neq ht g _ k cap h).1

end TripletMax
