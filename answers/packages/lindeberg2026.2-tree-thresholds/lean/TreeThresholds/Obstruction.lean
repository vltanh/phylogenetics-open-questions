module

public import TreeThresholds.DelayWitness

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

open Nat.Partrec Obstruction

/-- `thm:delay` The vertex-count test uses only bounded simulation. -/
theorem simulation_primitive : Primrec (fun a : ℕ × ℕ => simulation a.1 a.2) := by
  exact Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))

/-- `thm:delay` The overlap constraints force the non-tree part of the class. -/
theorem delayed_iff (e : ℕ) : delayedQuery e ↔ ∃ m, simulation e m = true := by
  constructor
  · rintro ⟨k,G,⟨_,_,t|⟨_,_,h⟩⟩,r⟩
    · exact (forbidden t r).elim
    exact ⟨_,by simpa only [Nat.add_sub_cancel] using h⟩
  rintro ⟨m,h⟩
  refine ⟨e+7+m,graph e m,⟨⟨root e m,top e m⟩,full e m,.inr ⟨by omega,by omega,?_⟩⟩,
    realizes e m⟩
  rw [Nat.add_sub_cancel,show e+7+m-(e+4+3) = m by omega]
  exact h

/-- `thm:delay` No uniform decision algorithm follows from class membership alone. -/
theorem no_uniform_test : ¬ ComputablePred delayedQuery := by
  intro h
  obtain ⟨f,hf,eq⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_,hf.comp Computable.encode,?_⟩
  funext c
  apply propext
  have k := delayed_iff (Encodable.encode c)
  rw [eq] at k
  dsimp only at k
  rw [k,Part.dom_iff_mem]
  simp only [simulation,Denumerable.ofNat_encode,Option.isSome_iff_exists,
    Code.evaln_complete,Option.mem_def]
  exact exists_comm

/-- `thm:delay` The witness bounds need not be computable as the leaf set varies. -/
theorem no_computable_bound :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, delayedQuery e →
      ∃ k ≤ f e, ∃ G, delayed (e+4) k G ∧ G.Realizes (overlap e) := by
  rintro ⟨f,hf,b⟩
  apply no_uniform_test
  refine ComputablePred.computable_iff.mpr
    ⟨_,simulation_primitive.to_comp.comp (Computable.id.pair hf),?_⟩
  funext e
  apply propext
  constructor
  · intro q
    obtain ⟨k,hk,G,⟨_,_,t|⟨_,_,h⟩⟩,r⟩ := b e q
    · exact (forbidden t r).elim
    rw [Nat.add_sub_cancel] at h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨x,Code.evaln_mono ((Nat.sub_le _ _).trans hk) hx⟩
  exact fun t => (delayed_iff e).mpr ⟨f e,t⟩

end TreeThresholdsDraft.Proof
