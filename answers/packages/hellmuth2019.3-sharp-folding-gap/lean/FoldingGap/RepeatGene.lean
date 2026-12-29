module

public import FoldingGap.Preimage

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

def repeatAt (T : Gene I S) (p : I) (a : S) (n : ℕ) : Gene I S :=
  { T with buds := fun i => T.buds i ++ (if i = p then List.replicate n a else []) }

variable {p : I} {n : ℕ}

omit [Fintype S] in
theorem same_buds (h : a ∈ T.buds p) :
    b ∈ (T.repeatAt p a n).buds i ↔ b ∈ T.buds i := by
  simp only [repeatAt, List.mem_append]
  refine or_iff_left_iff_imp.mpr ?_
  split
  · rename_i e
    subst p
    intro x
    simpa [(List.mem_replicate.mp x).2] using h
  · simp

omit [Fintype S] in
theorem same_port (h : a ∈ T.buds p) :
    (T.repeatAt p a n).port i b ↔ T.port i b :=
  or_congr (same_buds h) Iff.rfl

theorem Good.repeat (ok : T.Good) (h : a ∈ T.buds p) (n : ℕ) : (T.repeatAt p a n).Good := by
  refine ⟨ok.species,ok.top,ok.noParent,ok.parent,ok.increasing,?_,ok.nonempty,?_⟩
  · intro i
    have h := ok.branching i
    simp only [degree,repeatAt,List.length_append] at *
    omega
  · exact fun i b => (ok.support i b).trans (or_congr (same_buds h).symm Iff.rfl)

variable [Fintype I]

omit [Fintype S] in
theorem repeat_genes (T : Gene I S) (p : I) (a : S) (n : ℕ) :
    (T.repeatAt p a n).genes = T.genes + n := by
  simp only [genes,repeatAt,List.length_append,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem p (mem_univ p)]
  · simp
  · intro b _ h; simp [h]

omit [Fintype S] in
theorem repeat_d (h : a ∈ T.buds p) (n : ℕ) (b : S) :
    (T.repeatAt p a n).d b = T.d b := by
  rw [site_count, site_count,filter_congr (fun i _ => and_congr Iff.rfl (same_port h))]
  rfl

def stretch (h : a ∈ T.buds p) (n : ℕ) : T.Code → (T.repeatAt p a n).Code
  | .plant => .plant
  | .node i => .node i
  | .tip b => .tip b
  | .joint s => .joint ⟨s.val,by rw [repeat_d h]; exact s.property⟩

omit [Fintype S] in
theorem stretch_gate (h : a ∈ T.buds p) (n : ℕ) (b : S) :
    stretch h n (T.gate b) = (T.repeatAt p a n).gate b := by
  by_cases q : 2 ≤ T.d b
  · have m := (repeat_d h n b).symm ▸ q
    rw [gate,dite_eq_left q,gate,dite_eq_left m]; rfl
  · have m : ¬2 ≤ (T.repeatAt p a n).d b := by rwa [repeat_d h]
    rw [gate,dite_eq_right q,gate,dite_eq_right m]; rfl

omit [Fintype S] in
theorem stretch_bijective (h : a ∈ T.buds p) (n : ℕ) : Function.Bijective (stretch h n) := by
  constructor
  · intro x y eq
    cases x <;> cases y <;> simp only [stretch] at eq <;> first
      | contradiction
      | cases eq; rfl
      | have q := congrArg Subtype.val (Code.joint.inj eq)
        exact congrArg Code.joint (Subtype.ext q)
  · intro v
    cases v with
    | plant => exact ⟨.plant,rfl⟩
    | node i => exact ⟨.node i,rfl⟩
    | tip b => exact ⟨.tip b,rfl⟩
    | joint s =>
      have m : 2 ≤ T.d s := by rw [← repeat_d h n]; exact s.property
      exact ⟨.joint ⟨s.val,m⟩,rfl⟩


end Gene

end FoldingGap
