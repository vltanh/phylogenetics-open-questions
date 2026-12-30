module

public import GalledMinors.WitnessDefs

@[expose] public section
namespace GalledMinors

open Vertex

variable {n : ℕ}

theorem slots_pos (hn : 0 < n) : 0 < slots n := by dsimp [slots]; positivity

@[simp] theorem serial_val (p : Incidence n) :
    (serial n p).val = p.2.2.val + 2 * p.2.1.val + (n * 2) * p.1.val := by
  rfl

@[simp] theorem target_left (h : Pair n) : target (leftPort h) = h := by
  rcases h with ⟨i, j⟩
  simp [target, leftPort]

@[simp] theorem target_right (h : Pair n) : target (rightPort h) = h := by
  rcases h with ⟨i, j⟩
  simp [target, rightPort]

theorem left_ne_right (h : Pair n) : leftPort h ≠ rightPort h := by
  intro he
  have := congrArg (fun p : Incidence n => p.2.2.val) he
  simp [leftPort, rightPort] at this

theorem target_fibre (p : Incidence n) (h : Pair n) :
    target p = h ↔ p = leftPort h ∨ p = rightPort h := by
  rcases p with ⟨i, j, b⟩
  rcases h with ⟨k, l⟩
  fin_cases b <;> simp [target, leftPort, rightPort, Prod.mk.injEq]
  aesop

@[simp] theorem arc_to_port (u : Vertex n) (p : Incidence n) :
    Arc u (.port p) ↔ u = .spine (serial n p) := by
  cases u <;> simp [Arc]

@[simp] theorem arc_to_bud (u : Vertex n) (p : Incidence n) :
    Arc u (.bud p) ↔ u = .port p := by
  cases u <;> simp [Arc]

@[simp] theorem arc_to_hybrid (u : Vertex n) (h : Pair n) :
    Arc u (.hybrid h) ↔ u = .port (leftPort h) ∨ u = .port (rightPort h) := by
  cases u <;> simp [Arc, target_fibre]

@[simp] theorem arc_to_tip (u : Vertex n) (h : Pair n) :
    Arc u (.tip h) ↔ u = .hybrid h := by
  cases u <;> simp [Arc]

@[simp] theorem arc_from_port (p : Incidence n) (v : Vertex n) :
    Arc (.port p) v ↔ v = .bud p ∨ v = .hybrid (target p) := by
  cases v <;> simp [Arc, eq_comm]

@[simp] theorem arc_from_hybrid (h : Pair n) (v : Vertex n) :
    Arc (.hybrid h) v ↔ v = .tip h := by
  cases v <;> simp [Arc, eq_comm]

@[simp] theorem bud_leaf (p : Incidence n) : Leaf Arc (.bud p) := by
  intro w; cases w <;> simp [Arc]

@[simp] theorem tip_leaf (p : Pair n) : Leaf Arc (.tip p) := by
  intro w; cases w <;> simp [Arc]

@[simp] theorem tail_leaf : Leaf (@Arc n) .tail := by
  intro w; cases w <;> simp [Arc]

theorem atMostOne_not_two {V : Type*} {R : V → V → Prop} {v : V}
    (h : ∀ a b, R v a → R v b → a = b) : ¬ Two R v := by
  rintro ⟨a, b, hab, hr⟩
  exact hab (h a b ((hr a).mpr (Or.inl rfl)) ((hr b).mpr (Or.inr rfl)))

theorem not_hybrid_spine (k : Fin (slots n)) : ¬ Hybrid Arc (.spine k) := by
  apply atMostOne_not_two
  intro a b ha hb
  cases a <;> cases b <;> simp_all [Arc, Fin.ext_iff]
  omega

theorem not_hybrid_port (p : Incidence n) : ¬ Hybrid Arc (.port p) := by
  apply atMostOne_not_two
  intro a b ha hb
  exact ((arc_to_port a p).mp ha).trans ((arc_to_port b p).mp hb).symm

theorem not_hybrid_bud (p : Incidence n) : ¬ Hybrid Arc (.bud p) := by
  apply atMostOne_not_two
  intro a b ha hb
  exact ((arc_to_bud a p).mp ha).trans ((arc_to_bud b p).mp hb).symm

theorem not_hybrid_tip (p : Pair n) : ¬ Hybrid Arc (.tip p) := by
  apply atMostOne_not_two
  intro a b ha hb
  exact ((arc_to_tip a p).mp ha).trans ((arc_to_tip b p).mp hb).symm

theorem not_hybrid_tail : ¬ Hybrid (@Arc n) .tail := by
  apply atMostOne_not_two
  intro a b ha hb
  cases a <;> cases b <;> simp_all [Arc, Fin.ext_iff]
  omega

@[simp] theorem is_hybrid (h : Pair n) : Hybrid Arc (.hybrid h) := by
  refine ⟨.port (leftPort h), .port (rightPort h), ?_, ?_⟩
  · simpa using left_ne_right h
  · intro w; exact arc_to_hybrid w h

theorem hybrid_iff (v : Vertex n) : Hybrid Arc v ↔ ∃ h, v = .hybrid h := by
  cases v <;> simp [not_hybrid_spine, not_hybrid_port, not_hybrid_bud,
    not_hybrid_tip, not_hybrid_tail]

theorem one_parent_port (p : Incidence n) : One (fun a b => Arc b a) (.port p) :=
  ⟨.spine (serial n p), fun w => arc_to_port w p⟩

theorem one_parent_bud (p : Incidence n) : One (fun a b => Arc b a) (.bud p) :=
  ⟨.port p, fun w => arc_to_bud w p⟩

theorem one_parent_tip (p : Pair n) : One (fun a b => Arc b a) (.tip p) :=
  ⟨.hybrid p, fun w => arc_to_tip w p⟩

theorem one_parent_spine (k : Fin (slots n)) (hk : k.val ≠ 0) :
    One (fun a b => Arc b a) (.spine k) := by
  refine ⟨.spine ⟨k.val - 1, by omega⟩, ?_⟩
  intro w
  cases w <;> simp [Arc, Fin.ext_iff]
  omega

theorem one_parent_tail (hn : 0 < n) : One (fun a b => Arc b a) (.tail : Vertex n) := by
  have hp := slots_pos hn
  refine ⟨.spine ⟨slots n - 1, by omega⟩, ?_⟩
  intro w
  cases w <;> simp [Arc, Fin.ext_iff]
  omega

theorem port_two_children (p : Incidence n) : Two Arc (.port p) := by
  exact ⟨.bud p, .hybrid (target p), by simp, fun w => arc_from_port p w⟩

theorem hybrid_one_child (h : Pair n) : One Arc (.hybrid h) :=
  ⟨.tip h, fun w => arc_from_hybrid h w⟩

theorem spine_two_children (k : Fin (slots n)) : Two Arc (.spine k) := by
  by_cases h : k.val + 1 < slots n
  · refine ⟨.port ((serial n).symm k), .spine ⟨k.val + 1, h⟩, by simp, ?_⟩
    intro w
    cases w with
    | spine l => simp [Arc, Fin.ext_iff, eq_comm]
    | port p =>
      simp only [Arc, port.injEq, reduceCtorEq, or_false]
      constructor
      · intro hp; apply (serial n).injective; simpa using hp.symm
      · intro hp; rw [hp, Equiv.apply_symm_apply]
    | bud p => simp [Arc]
    | hybrid p => simp [Arc]
    | tip p => simp [Arc]
    | tail => simp [Arc]; omega
  · have he : k.val + 1 = slots n := by omega
    refine ⟨.port ((serial n).symm k), .tail, by simp, ?_⟩
    intro w
    cases w with
    | spine l => simp [Arc]; omega
    | port p =>
      simp only [Arc, port.injEq, reduceCtorEq, or_false]
      constructor
      · intro hp; apply (serial n).injective; simpa using hp.symm
      · intro hp; rw [hp, Equiv.apply_symm_apply]
    | bud p => simp [Arc]
    | hybrid p => simp [Arc]
    | tip p => simp [Arc]
    | tail => simp [Arc, he]

theorem rank_increases {u v : Vertex n} (h : Arc u v) : rank u < rank v := by
  cases u <;> cases v <;> simp_all only [Arc, rank]
  all_goals omega

theorem acyclic (v : Vertex n) : ¬ Relation.TransGen Arc v v := by
  intro h
  have key {a b : Vertex n} (hh : Relation.TransGen Arc a b) : rank a < rank b := by
    induction hh with
    | single hh => exact rank_increases hh
    | tail hab hbc ih => exact lt_trans ih (rank_increases hbc)
  exact (Nat.lt_irrefl _) (key h)

theorem root_no_parent (hn : 0 < n) (v : Vertex n) : ¬ Arc v (root n hn) := by
  cases v <;> simp [root, Arc]

end GalledMinors
