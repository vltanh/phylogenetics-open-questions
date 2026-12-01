module
public import ModularBlowup

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

def codePort (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V)) (i j : V) : ℕ :=
  if R i j then (label j).val+1 else 0

omit [DecidableEq V] in
@[simp] theorem code_live (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V)) (i j : V) :
    live (codePort R label) i j ↔ R i j := by
  by_cases a : R i j <;> simp [live,codePort,a]

def position {p : ℕ} (u : V×Fin p) : V×ℕ := (u.1,u.2.val+1)

omit [Fintype V] [DecidableEq V] in
theorem position_inj {p : ℕ} : Function.Injective (position (V:=V) (p:=p)) := by
  rintro ⟨i,k⟩ ⟨j,t⟩ h
  simp only [position,Prod.mk.injEq,Nat.add_left_inj] at h
  exact Prod.ext h.1 (Fin.ext h.2)

def codedArc (p : ℕ) (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V)) (u v : V×Fin p) :=
  blowArc (codePort R label) (position u) (position v)

omit [DecidableEq V] in
theorem coded_arc_iff {p : ℕ} (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V))
    (u v : V×Fin p) : codedArc p R label u v ↔
      (u.1=v.1 ∧ v.2.val=u.2.val+1) ∨ (R u.1 v.1 ∧ u.2.val=(label v.1).val ∧ v.2.val=0) := by
  unfold codedArc blowArc position codePort
  by_cases h : R u.1 v.1 <;> simp [h,eq_comm]

omit [DecidableEq V] in
theorem coded_height {p : ℕ} (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V))
    (t : V→ℕ) (inc : ∀ i j, R i j → t i<t j) (u v : V×Fin p) (h : codedArc p R label u v) :
    p*t u.1 + u.2.val < p*t v.1 + v.2.val := by
  rcases (coded_arc_iff _ _ _ _).mp h with ⟨eq,k⟩|⟨r,_,_⟩
  · rw [eq,k]; omega
  · have low := Nat.mul_le_mul_left p (inc _ _ r)
    rw [Nat.mul_succ] at low
    have up := u.2.isLt; omega

theorem coded_outdegree {p : ℕ} (R : V→V→Prop) (label : V ≃ Fin (Fintype.card V)) (u : V×Fin p) :
    (univ.filter (codedArc p R label u)).card≤2 := by
  let chain := univ.filter (fun v : V×Fin p => u.1=v.1 ∧ v.2.val=u.2.val+1)
  let cross := univ.filter (fun v : V×Fin p => R u.1 v.1 ∧ u.2.val=(label v.1).val ∧ v.2.val=0)
  have sizeC : chain.card≤1 := by
    apply card_le_one.mpr
    rintro ⟨a,k⟩ h ⟨b,t⟩ g
    have a := (mem_filter.mp h).2
    have b := (mem_filter.mp g).2
    exact Prod.ext (a.1.symm.trans b.1) (Fin.ext (a.2.trans b.2.symm))
  have sizeX : cross.card≤1 := by
    apply card_le_one.mpr
    rintro ⟨a,k⟩ h ⟨b,t⟩ g
    have a := (mem_filter.mp h).2
    have b := (mem_filter.mp g).2
    exact Prod.ext (label.injective (Fin.ext (a.2.1.symm.trans b.2.1))) (Fin.ext (a.2.2.trans b.2.2.symm))
  have eq : univ.filter (codedArc p R label u) = chain ∪ cross := by
    ext v; simp [chain,cross,coded_arc_iff]
  rw [eq]
  exact (card_union_le _ _).trans (by omega)

theorem coded_indegree {p : ℕ} (large : Fintype.card V ≤ p) (R : V→V→Prop)
    (label : V ≃ Fin (Fintype.card V)) (v : V×Fin p) :
    (univ.filter (fun u => codedArc p R label u v)).card =
      if v.2.val=0 then (univ.filter (fun i => R i v.1)).card else 1 := by
  by_cases h : v.2.val=0
  · let pos : Fin p := ⟨(label v.1).val,by have := (label v.1).isLt; omega⟩
    have eq : (univ.filter (fun u => codedArc p R label u v)) =
        (univ.filter (fun i => R i v.1)).image fun i => (i,pos) := by
      ext ⟨j,t⟩
      simp [coded_arc_iff,h,pos,Fin.ext_iff,eq_comm]
    rw [eq,Finset.card_image_of_injective _ (by intro a b eq; exact (Prod.mk.inj eq).1),ite_eq_left h]
  · let prev : Fin p := ⟨v.2.val-1,by have := v.2.isLt; omega⟩
    have eq : (univ.filter (fun u => codedArc p R label u v)) = {(v.1,prev)} := by
      ext ⟨j,t⟩
      simp [coded_arc_iff,h,prev,Fin.ext_iff]
      omega
    simp [eq,h]

end NetworkRankings
