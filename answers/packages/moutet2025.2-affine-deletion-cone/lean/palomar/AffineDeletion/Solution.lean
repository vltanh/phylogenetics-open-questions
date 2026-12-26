import AffineDeletion.Fork

namespace AffineDeletionChallenge
open AffineDeletion
variable {V E : Type*} [Fintype V] [Fintype E]
variable {K L : Type*} [Fintype K] [Fintype L]

theorem events_nested {m : ℕ} (P C P' C' : Row m)
    (hp : Included P' P) (hc : Included C' C) :
    events P' C' ≤ events P C + erasedN C' C := by
  exact AffineDeletion.events_nested P C P' C' hp hc

theorem length_is_deleted_residues {m : ℕ} (P C : Row m) (h : Included C P) :
    size P - size C = (lostLength P C : ℝ) := by
  exact AffineDeletion.length_is_deleted_residues P C h

theorem cost_decomposition {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v)) :
    totalCost src dst α β A - totalCost src dst α β C =
      (∑ v, coefficient src dst α β v * erased (C v) (A v)) +
      ∑ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) := by
  exact AffineDeletion.cost_decomposition src dst α β A C hsub

theorem cost_gap {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (ha : ∀ e, 0 ≤ α e) (hsub : ∀ v, Included (C v) (A v)) :
    (∑ v, coefficient src dst α β v * erased (C v) (A v)) ≤
      totalCost src dst α β A - totalCost src dst α β C := by
  exact AffineDeletion.cost_gap src dst α β A C ha hsub

theorem exact_optimizer_criterion {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v))
    (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, 0 ≤ coefficient src dst α β v * erased (C v) (A v)) :
    totalCost src dst α β A = totalCost src dst α β C ↔
      (∀ v, coefficient src dst α β v * erased (C v) (A v) = 0) ∧
      (∀ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) = 0) := by
  exact AffineDeletion.exact_optimizer_criterion src dst α β A C hsub ha hc

theorem canonical_feasible {m : ℕ} (src dst : E → V) (obs : V → Row m) :
    Feasible src dst (canonical src dst obs) := by
  exact AffineDeletion.canonical_feasible src dst obs

theorem canonical_at_leaf {m : ℕ} (src dst : E → V) (obs : V → Row m)
    (v : V) (hv : NoOut src v) : canonical src dst obs v = obs v := by
  exact AffineDeletion.canonical_at_leaf src dst obs v hv

theorem canonical_below {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    ∀ v, Included (canonical src dst obs v) (A v) := by
  exact AffineDeletion.canonical_below src dst obs A hA hfit

theorem canonical_optimal {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 ≤ coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst α β (canonical src dst obs) ≤ totalCost src dst α β A := by
  exact AffineDeletion.canonical_optimal src dst α β obs A ha hc hA hfit

theorem canonical_unique {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  exact AffineDeletion.canonical_unique src dst α β obs A ha hc hA hfit heq

theorem canonical_root_fixed {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) (r : V)
    (hcover : ∀ i, ∃ l, NoOut src l ∧ Reach src dst r l ∧ obs l i = true) :
    canonical src dst obs r = A r := by
  exact AffineDeletion.canonical_root_fixed src dst obs A hA hfit r hcover

theorem canonical_unique_with_fixed {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, canonical src dst obs v = A v ∨ 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  exact AffineDeletion.canonical_unique_with_fixed src dst α β obs A ha hc hA hfit heq

theorem uniform_coefficient_bound (src dst : E → V) (α β : ℝ) (v : V)
    (d : ℕ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hin : degree dst v ≤ 1) (hout : d ≤ degree src v) :
    ((d : ℝ) - 1) * β - α ≤ coefficient src dst (fun _ => α) (fun _ => β) v := by
  exact AffineDeletion.uniform_coefficient_bound src dst α β v d ha hb hin hout

theorem common_cost_optimal {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α ≤ ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs) ≤
      totalCost src dst (fun _ => α) (fun _ => β) A := by
  exact AffineDeletion.common_cost_optimal src dst obs A d α β ha hb hthreshold hdegree hA hfit

theorem common_cost_unique {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α < ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst (fun _ => α) (fun _ => β) A =
      totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs)) :
    A = canonical src dst obs := by
  exact AffineDeletion.common_cost_unique src dst obs A d α β ha hb hthreshold hdegree hA hfit heq

theorem fork_cost_identity {K : Type*} [Fintype K] (a b : ℝ) (α β : K → ℝ)
    (side : K → Bool) :
    forkCost a b α β side earlyRow - forkCost a b α β side fullRow =
      a - ((∑ k, β k) - b) := by
  exact AffineDeletion.fork_cost_identity a b α β side

theorem fork_canonical [Nonempty K] [Nonempty L] (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    canonical (@forkSrc K L) forkDst (forkRows side earlyRow) = forkRows side earlyRow := by
  exact AffineDeletion.fork_canonical side ht hf

theorem realized_fork_gap [Nonempty K] [Nonempty L] (a b : ℝ) (α β : K → ℝ)
    (γ δ : L → ℝ) (side : K → Bool) (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) -
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) = a - ((∑ k, β k) - b) := by
  exact AffineDeletion.realized_fork_gap a b α β γ δ side ht hf

theorem realized_fork_counterexample [Nonempty K] [Nonempty L] (a b : ℝ)
    (α β : K → ℝ) (γ δ : L → ℝ) (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false)
    (hfail : (∑ k, β k) - b < a) :
    Feasible (@forkSrc K L) forkDst (forkRows side fullRow) ∧
    FitsLeaves (@forkSrc K L) (forkRows side earlyRow) (forkRows side fullRow) ∧
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) <
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) := by
  exact AffineDeletion.realized_fork_counterexample a b α β γ δ side ht hf hfail

theorem threshold_degree (d : ℕ) (hd : 2 ≤ d) :
    ∀ v : ForkNode (Fin d) (Fin (d - 1)), ¬ NoOut forkSrc v →
      degree forkDst v ≤ 1 ∧ d ≤ degree forkSrc v := by
  exact AffineDeletion.threshold_degree d hd

theorem common_threshold_failure (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (hfail : ((d : ℝ) - 1) * β < α) :
    Feasible (@forkSrc (Fin d) (Fin (d - 1))) forkDst (thresholdRows d fullRow) ∧
    FitsLeaves forkSrc (thresholdRows d earlyRow) (thresholdRows d fullRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) <
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  exact AffineDeletion.common_threshold_failure d hd α β hfail

theorem common_threshold_tie (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (heq : ((d : ℝ) - 1) * β = α) :
    thresholdRows d fullRow ≠ canonical (@forkSrc (Fin d) (Fin (d - 1))) forkDst
      (thresholdRows d earlyRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) =
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  exact AffineDeletion.common_threshold_tie d hd α β heq

end AffineDeletionChallenge
