module

public import StrictTransfer.ExampleDefs
public import StrictTransfer.Search

@[expose] public section

namespace StrictTransfer.Proof
open Finset

set_option maxHeartbeats 3000000

theorem sample_order : TreeOrder Sample := by
  unfold TreeOrder
  decide +kernel

theorem extended_order : TreeOrder Full := by
  unfold TreeOrder
  decide +kernel

theorem reject_one : ∀ r d, tryOne r d = false := by
  decide +kernel

theorem sampled_witness : Recognizes twice tip top geneTree := by
  unfold Recognizes Ordered Proper Touch
  decide +kernel

theorem ghost_witness : Recognizes once embedTip fullTop geneTree := by
  unfold Recognizes Ordered Proper Touch
  decide +kernel

theorem sampled_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Sample 0) tip (fun _ => 0) ≠ geneTree := by
  decide +kernel

theorem ghost_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Full 0) embedTip (fun _ => 0) ≠ geneTree := by
  decide +kernel

theorem no_single : ¬feasible tip top geneTree 1 := by
  rintro ⟨w,h⟩
  obtain ⟨p,u,c⟩ := (recognize_iff w tip sample_order top geneTree).2 h
  have a := p 0
  have b : ¬ (w 0).2 ≤ (w 0).1 := fun e =>
    u 0 0 le_rfl _ _ (Or.inl rfl) (Or.inr rfl) (lt_of_le_of_ne e a.2.2.symm)
  have d : ¬ (w 0).1 ≤ (w 0).2 := fun e =>
    u 0 0 le_rfl _ _ (Or.inr rfl) (Or.inl rfl) (lt_of_le_of_ne e a.2.2)
  have f : (fun _ : Fin 1 => w 0) = w := by funext i; fin_cases i; rfl
  have z := reject_one (w 0).1 (w 0).2
  unfold tryOne at z
  simp only [a.1,a.2.1,d,b,false_or,ite_false,Prod.eta,f,c,decide_true] at z
  exact Bool.noConfusion z

theorem sampled_minimum : best tip top geneTree 2 = 2 := by
  have ok : feasible tip top geneTree 2 :=
    ⟨twice,(recognize_iff twice tip sample_order top geneTree).1 sampled_witness⟩
  apply Nat.le_antisymm ((budget tip top geneTree sample_order 2 2 le_rfl).2 ⟨_,le_rfl,ok⟩)
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨k,hk,e⟩ := (budget tip top geneTree sample_order 2 1 (by decide)).1 (Nat.le_of_lt_succ h)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · obtain ⟨w,_,g,hg,eg⟩ := e
    have hw : w = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    have hx : g = fun _ => 0 := funext fun x => Nat.eq_zero_of_le_zero (hg.1 x)
    exact sampled_zero (hw ▸ hx ▸ eg)
  · exact no_single e

theorem extended_minimum : best embedTip fullTop geneTree 1 = 1 := by
  have ok : feasible embedTip fullTop geneTree 1 :=
    ⟨once,(recognize_iff once embedTip extended_order fullTop geneTree).1 ghost_witness⟩
  apply Nat.le_antisymm ((budget embedTip fullTop geneTree extended_order 1 1 le_rfl).2
    ⟨_,le_rfl,ok⟩)
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨k,hk,e⟩ := (budget embedTip fullTop geneTree extended_order 1 0 (by decide)).1
    (Nat.le_of_lt_succ h)
  have hk' := Nat.eq_zero_of_le_zero hk
  subst k
  obtain ⟨w,_,g,hg,eg⟩ := e
  have hw : w = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
  have hx : g = fun _ => 0 := funext fun x => Nat.eq_zero_of_le_zero (hg.1 x)
  exact ghost_zero (hw ▸ hx ▸ eg)

end StrictTransfer.Proof
