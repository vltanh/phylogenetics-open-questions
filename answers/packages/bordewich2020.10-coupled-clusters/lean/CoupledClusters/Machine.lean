module

public import CoupledClusters.Search

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

lemma run_host {select : Profile → ℕ → Host} {M : Machine} {k time : ℕ}
    (hp : good P) (idx : indexed select)
    (run : executes M P k time (searchAnswer P k (select P k))) :
    FindsIn M P k time := by
  obtain ⟨ans,out,steps,h⟩ := run
  exact ⟨ans,out,steps,(Proof.search hp (fun s => (idx P k hp s).1)).2 _ _ h⟩

def generous (b : ℕ) := b + (2^b * (b+2) + b)

lemma generous_computable : Computable generous := by
  apply Primrec.to_comp
  have power : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact Primrec.nat_add.comp Primrec.id (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (power.comp (Primrec.const _) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const _))) Primrec.id)

/-- `thm:joint` A compiled host search suffices for the joint parameter. -/
theorem Proof.fpt_couplings_of_run {select : Profile → ℕ → Host} (run : HostRun select) : FPTBuild (fun P k => k + (coupled P).card) := by
  obtain ⟨idx,M,f,c,m,h,r⟩ := run
  refine ⟨M,fun b => f (generous b),c,m,h.comp generous_computable,?_⟩
  intro P k hp
  let b := k + (coupled P).card
  have le : k ≤ b := Nat.le_add_right _ _
  have le' : (coupled P).card ≤ b := Nat.le_add_left _ _
  refine run_host hp idx (r P k hp (generous b) (le.trans (Nat.le_add_right _ _)) ?_)
  intro s
  have bound := (idx P k hp s).2
  have prod := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    (Nat.add_le_add_right le 2)
  unfold generous
  omega

/-- `thm:actual` A compiled host search suffices for the selected-width parameter. -/
theorem Proof.fpt_selected_width_of_run {select : Profile → ℕ → Host} (run : HostRun select) :
    ∃ select : Profile → ℕ → Host,
      (∀ P k, good P → SeparatelyFeasible P k → ValidHost P k (select P k) ∧
        width P (select P k) ≤ 2^k*(k+2)-1+(coupled P).card) ∧
      FPTBuild (fun P k => k + width P (select P k)) := by
  obtain ⟨idx,M,f,c,m,h,r⟩ := run
  exact ⟨select,idx,M,f,c,m,h,fun P k hp =>
    run_host hp idx (r P k hp _ (Nat.le_add_right _ _) (fun _ => le_rfl))⟩

/-- `thm:near` A compiled packing and host search suffices for the near-capacity promise. -/
theorem Proof.fpt_anchors_of_run (run : PackedRun) : FPTOn (fun P k => 2^k-1 ≤ (anchors P).card) := by
  obtain ⟨select,M,f,c,idx,m,h,r⟩ := run
  refine ⟨M,f,c,m,h,?_⟩
  intro P k hp near
  obtain ⟨ans,out,steps,result⟩ := r P k hp near
  refine ⟨ans,out,steps,?_⟩
  change answerSpec P k ans out
  split at result
  next yes =>
    have ok := fun s => (idx _ k yes.2 s).1
    exact packed_answer hp near yes ((Proof.search yes.2 ok).2 _ _ result)
  next no =>
    have bad : ¬ Feasible P k := by
      intro p
      obtain ⟨a,b,_⟩ := (Proof.packing hp near (le_refl k)).mp p
      exact no ⟨a,b⟩
    simp [answerSpec,result,bad]

end
end CoupledClustersChallenge
