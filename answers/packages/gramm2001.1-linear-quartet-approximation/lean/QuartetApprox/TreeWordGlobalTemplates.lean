module
public import QuartetApprox.TreeWordGlobalCode
public import QuartetApprox.MachineExact
@[expose] public section
namespace QuartetApprox.TreeWordGlobal

local instance (b : Nat) (T : Tree Nat) : Decidable (onLabels b T) := by
  unfold onLabels
  infer_instance

/-- This finite list is compiled once for the fixed approximation
parameter; its label-permutation filter does not inspect runtime input. -/
def templates (b : Nat) : List (Tree Nat) :=
  (backboneTrees (List.range b) b).filter (fun T => decide (onLabels b T))
def templateAt (b : Nat) (i : Fin (templates b).length) : Tree Nat := (templates b)[i.val]

theorem template_valid (b : Nat) (i : Fin (templates b).length) : onLabels b (templateAt b i) := by
  have hm : templateAt b i∈templates b := List.getElem_mem i.isLt
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem mem_templates {b : Nat} (T : Tree Nat) (mem : T∈backboneTrees (List.range b) b)
    (valid : onLabels b T) : T∈templates b := List.mem_filter.mpr ⟨mem,by simpa only [decide_eq_true_eq] using valid⟩

theorem initial_template_mem (b : Nat) (hb : 0<b) : machineChain (b-1)∈templates b := by
  have valid := machineChain_valid b hb
  apply mem_templates _ _ valid
  apply mem_backboneTrees
  · simpa only [List.length_range] using valid.length_eq
  · intro x hx; exact valid.mem_iff.mp hx

theorem templates_nonempty (b : Nat) (hb : 0<b) : templates b≠[] := by
  intro he
  have hm := initial_template_mem b hb
  rw [he] at hm
  cases hm

structure Backend where
  machine : Machine
  constant : Nat
  degree : Nat
  correct : TreeWordLocalBackend.Spec machine constant degree

theorem backend_exists : Nonempty Backend := by
  obtain ⟨M,C,d,correct⟩ := TreeWordLocalBackend.exists_machine
  exact ⟨⟨M,C,d,correct⟩⟩
noncomputable def backend : Backend := Classical.choice backend_exists

structure Installer (b : Nat) (T : Tree Nat) where
  machine : Machine
  constant : Nat
  degree : Nat
  correct : TreeWordInstallerCall.Spec b T machine constant degree

theorem installer_exists (b : Nat) (T : Tree Nat) (valid : onLabels b T) : Nonempty (Installer b T) := by
  obtain ⟨M,C,d,correct⟩ := TreeWordInstallerCall.exists_machine b T valid
  exact ⟨⟨M,C,d,correct⟩⟩
noncomputable def installerAt (b : Nat) (i : Fin (templates b).length) : Installer b (templateAt b i) :=
  Classical.choice (installer_exists b (templateAt b i) (template_valid b i))

end QuartetApprox.TreeWordGlobal
