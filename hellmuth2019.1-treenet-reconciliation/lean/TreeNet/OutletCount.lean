module
public import Mathlib
@[expose] public section
namespace TreeNet
open Finset
variable {I U : Type*} [Fintype I] [Nonempty I] [Fintype U] [DecidableEq U]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- Choices at two child occurrences admit different routing outlets.
The source union permits repeated indices. -/
def Separates (out : ∀ i, A i → Finset U) (f : ∀ i, A i) : Prop :=
  ∃ i j u v, u ∈ out i (f i) ∧ v ∈ out j (f j) ∧ u ≠ v

omit [Fintype I] [Fintype U] [∀ i, Fintype (A i)] in
/-- Exactly the failing assignments have all child outlet sets equal to
one and the same singleton. Each eligible position has at least one outlet. -/
theorem failure_iff (out : ∀ i, A i → Finset U)
    (inh : ∀ i a, (out i a).Nonempty) (f : ∀ i, A i) :
    ¬ Separates out f ↔ ∃ u, ∀ i, out i (f i) = {u} := by
  classical
  constructor
  · intro h
    let i := Classical.arbitrary I
    obtain ⟨u,hu⟩ := inh i (f i)
    refine ⟨u,fun j => ?_⟩
    obtain ⟨v,hv⟩ := inh j (f j)
    have eq (w : U) (hw : w∈out j (f j)) : w=u := by
      by_contra ne; exact h ⟨j,i,w,u,hw,hu,ne⟩
    ext w
    constructor
    · intro hw; exact mem_singleton.mpr (eq _ hw)
    · intro hw; rw [mem_singleton.mp hw,←eq v hv]; exact hv
  · rintro ⟨u,all⟩ ⟨i,j,v,w,hv,hw,ne⟩
    rw [all i,mem_singleton] at hv
    rw [all j,mem_singleton] at hw
    exact ne (hv.trans hw.symm)

omit [DecidableEq U] [Fintype I] [Fintype U] [∀ i, Fintype (A i)] in
/-- A failure has a unique common singleton outlet. -/
theorem common_unique (out : ∀ i, A i → Finset U) (f : ∀ i, A i) {u v : U}
    (hu : ∀ i, out i (f i) = {u}) (hv : ∀ i, out i (f i) = {v}) : u=v := by
  let i := Classical.arbitrary I
  exact Finset.singleton_inj.mp ((hu i).symm.trans (hv i))

omit [Nonempty I] [∀ i, Fintype (A i)] in
/-- The cardinal of dependent tuples satisfying independent coordinate tests. -/
theorem pi_count (P : ∀ i, A i → Prop) :
    Nat.card {f : ∀ i, A i // ∀ i, P i (f i)} = ∏ i, Nat.card {a : A i // P i a} := by
  classical
  let e : {f : ∀ i, A i // ∀ i, P i (f i)} ≃ (∀ i, {a : A i // P i a}) :=
    ⟨fun f i => ⟨f.val i,f.property i⟩,
     fun g => ⟨fun i=>(g i).val,fun i=>(g i).property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Nat.card_congr e,Nat.card_pi]

theorem test_count {P : Type*} [Fintype P] (f : P → Prop) [DecidablePred f] :
    Nat.card {x : P // f x} = ∑ x, if f x then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

/-- Exact map count for one speciation, with arbitrary finite child state
spaces, arbitrary arity and arbitrary (possibly overlapping) outlet sets. -/
theorem speciation_count (out : ∀ i, A i → Finset U)
    (inh : ∀ i a, (out i a).Nonempty) :
    Nat.card {f : ∀ i, A i // Separates out f} =
      (∏ i, Nat.card (A i)) - ∑ u : U, ∏ i, Nat.card {a : A i // out i a = {u}} := by
  classical
  have per (f : ∀ i, A i) : (if Separates out f then 1 else 0) +
      (∑ u : U, if ∀ i, out i (f i) = {u} then 1 else 0) = (1:ℕ) := by
    by_cases h : Separates out f
    · have none (u : U) : ¬ ∀ i, out i (f i) = {u} :=
        fun e => ((failure_iff out inh f).mpr ⟨u,e⟩) h
      simp [h,none]
    · obtain ⟨u,hu⟩ := (failure_iff out inh f).mp h
      rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim),zero_add,Finset.sum_eq_single u]
      · simp [hu]
      · intro v _ ne
        simp [show ¬ ∀ i, out i (f i) = {v} from fun hv => ne (common_unique out f hv hu)]
      · simp
  have total : (∑ f : ∀ i,A i, ((if Separates out f then 1 else 0) +
      (∑ u : U, if ∀ i, out i (f i) = {u} then 1 else 0))) = ∑ _f : ∀ i,A i, (1:ℕ) :=
    Finset.sum_congr rfl (fun f _ => per f)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun (f : ∀ i,A i) (u : U) =>
    if ∀ i, out i (f i) = {u} then (1:ℕ) else 0)] at total
  have count (u : U) : (∑ f : ∀ i,A i, if ∀ i, out i (f i) = {u} then (1:ℕ) else 0) =
      ∏ i, Nat.card {a : A i // out i a = {u}} := by
    rw [← test_count]
    exact pi_count (fun i a => out i a = {u})
  simp_rw [count] at total
  rw [← test_count] at total
  have size : (∑ _f : ∀ i, A i, (1:ℕ)) = ∏ i, Nat.card (A i) := by
    simp [Nat.card_eq_fintype_card,Fintype.card_pi]
  rw [size] at total
  omega

end TreeNet
