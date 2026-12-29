module

public import SprtaAugmentation.NetworkDefs
public import SprtaAugmentation.RetainDefs
public import SprtaAugmentation.BlocksDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace SprtaAugmentationChallenge
open SprtaAugmentation
open Finset
open scoped Classical

theorem network_acyclic {A E : Type*}
    (t : Tree A E) (ok : t.indexed) : Acyclic (Arc t.script) := by
  sorry

theorem network_arities {A E : Type*}
    (t : Tree A E) (pairing : t.inputs.Perm t.outputs) :
    t.arities := by
  sorry

theorem network_size {A E : Type*}
    (t : Tree A E) (pairing : t.inputs.Perm t.outputs) :
    t.script.length + 3 = 5 * t.leaves.length + 2 * t.inputs.length ∧
      (mergesAt t.script).card + 1 = t.leaves.length + t.inputs.length := by
  sorry

theorem merge_chain {A E : Type*} (on : E → Bool)
    (v : View A) (h : List E) (few : (h.filter on).length ≤ 1) :
    merges on v h = (if h.any on then .empty else v, send on v h) := by
  sorry

theorem routing_rule {A E : Type*} (on : E → Bool)
    (t : Tree A E) (inside : Bool)
    (ht : t.compatible on inside) : WellRouted on inside t := by
  sorry

theorem compatible_display {A E : Type*} [DecidableEq E] (on : E → Bool)
    (t : Tree A E) (ok : t.compatible on false) :
    t.display on = t.spr on := by
  sorry

theorem backbone_display {A E : Type*} [DecidableEq E]
    (t : Tree A E) :
    t.display (fun _ => false) = t.plain := by
  sorry

theorem single_display {A E : Type*} [DecidableEq E]
    (t : Tree A E) (hn : t.inputs.Nodup) (e : E) (hl : t.legal e) :
    t.display (singleMove e) = t.spr (singleMove e) := by
  sorry

theorem independent_moves (on : ℕ → Bool)
    (n : ℕ) (other : ℕ → Bool) :
    (blocks n).display on = (blocks n).display other ↔ ∀ i < n, on i = other i := by
  sorry

theorem interaction_criterion {V : Type*} {E : Type*} (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)
    (hb : Acyclic base) :
    Acyclic (Augmented base chosen tail head) ↔
      Acyclic (Interaction base chosen tail head) := by
  sorry

theorem port_reduction {I : Type*} {m : ℕ} (source target : Fin m → I) (chosen : Fin m → Prop)
    :
    Acyclic (Augmented (Chain (2 * m)) chosen (portTail source) (portHead target)) ↔
      Acyclic (Proposal chosen source target) := by
  sorry

theorem weighted_threshold_reduction {I : Type*} {m : ℕ} (source target : Fin m → I)
    (available : Finset (Fin m))
    (w : Fin m → ℚ) (threshold : ℚ) :
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Augmented (Chain (2 * m)) (fun e => e ∈ F)
        (portTail source) (portHead target)) ∧ threshold ≤ retainedWeight w F) ↔
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Proposal (fun e => e ∈ F) source target) ∧
        threshold ≤ retainedWeight w F) := by
  sorry

theorem free_pendant_ports_acyclic {I : Type*} {m : ℕ} (source target : Fin m → I) (chosen : Fin m → Prop)
    :
    Acyclic (Augmented (Chain (2 * m)) chosen (portHead source) (portTail target)) := by
  sorry

theorem sink_rule {E : Type*} {R : E → E → Prop} [DecidableEq E]
    (S : Finset E) (hne : S.Nonempty) :
    Acyclic (Restrict R S) ↔
    ∃ x ∈ S, (∀ y ∈ S, ¬R x y) ∧ Acyclic (Restrict R (S.erase x)) := by
  sorry

theorem table_exact {E : Type*} {R : E → E → Prop} [DecidableEq E]
    (good : Finset E → Prop) (tab : Table R good) (S : Finset E) :
    good S ↔ Acyclic (Restrict R S) := by
  sorry

theorem mass_step {E : Type*} [DecidableEq E]
    (w : E → ℚ) (S : Finset E) (e : E) (he : e ∈ S) :
    mass w S = mass w (S.erase e) + w e := by
  sorry

theorem best_exists {E : Type*}
    (good : Finset E → Prop) (empty : good ∅) (w : E → ℚ)
    (c : Finset E) : ∃ s, Best good w c s := by
  sorry

theorem component_cycles {E : Type*} {R : E → E → Prop} [DecidableEq E] {C : Finset (Finset E)}
    (parts : Components R C)
    (f : Finset E → Finset E) (sub : ∀ c ∈ C, f c ⊆ c) :
    Acyclic (Restrict R (C.biUnion f)) ↔ ∀ c ∈ C, Acyclic (Restrict R (f c)) := by
  sorry

theorem optimum_union {E : Type*} {R : E → E → Prop} [DecidableEq E] {C : Finset (Finset E)}
    (parts : Components R C) (good : Finset E → Prop)
    (tab : Table R good) (w : E → ℚ) (f : Finset E → Finset E)
    (best : ∀ c ∈ C, Best good w c (f c)) :
    Acyclic (Restrict R (C.biUnion f)) ∧
    ∀ S, Acyclic (Restrict R S) → mass w S ≤ mass w (C.biUnion f) := by
  sorry

theorem optimal_retention {E : Type*} [DecidableEq E] {C : Finset (Finset E)}
    {V : Type*} (base : V → V → Prop) (hb : Acyclic base)
    (tail head : E → V) (parts : Components (fun e f => Walk base (head e) (tail f)) C)
    (good : Finset E → Prop) (tab : Table (fun e f => Walk base (head e) (tail f)) good)
    (w : E → ℚ) (f : Finset E → Finset E) (best : ∀ c ∈ C, Best good w c (f c)) :
    Acyclic (Augmented base (fun e => e ∈ C.biUnion f) tail head) ∧
    ∀ S : Finset E, Acyclic (Augmented base (fun e => e ∈ S) tail head) →
      mass w S ≤ mass w (C.biUnion f) := by
  sorry

end SprtaAugmentationChallenge
