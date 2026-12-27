module

public import ReflectiveLevel.Frame
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
open Network

lemma indeg_pred (N : Network X s) (v : Fin s) : InDegree N v = (region (Inp (Arc N) v)).card := by
  classical
  unfold InDegree
  refine card_bij' (fun e _ => e.1) (fun u _ => (u,v)) ?_ ?_ ?_ ?_
  · rintro ⟨u,w⟩ hw
    simp [Inp,Arc] at *
    exact hw.2 ▸ hw.1
  · intro u hu
    simp [Inp,Arc] at *
    exact hu
  · rintro ⟨u,w⟩ h
    simp at *
    exact h.2.symm
  intro u _
  rfl

lemma outdeg_pred (N : Network X s) (v : Fin s) : OutDegree N v = (region (Arc N v)).card := by
  classical
  unfold OutDegree
  refine card_bij' (fun e _ => e.2) (fun u _ => (v,u)) ?_ ?_ ?_ ?_
  · rintro ⟨w,u⟩ hw
    simp [Arc] at *
    exact hw.2 ▸ hw.1
  · intro u hu
    simp [Arc] at *
    exact hu
  · rintro ⟨w,u⟩ h
    simp at *
    exact h.2.symm
  intro u _
  rfl

lemma degrees (h : Binary N) (v : Fin s) :
    if v = N.root then N.InDegree v = 0 ∧ (N.OutDegree v = 0 ∨ N.OutDegree v = 2)
    else (N.InDegree v = 1 ∧ (N.OutDegree v = 0 ∨ N.OutDegree v = 2)) ∨
      (N.InDegree v = 2 ∧ N.OutDegree v = 1) := by
  have hv := h.2.2.2.2
  split at hv
  next e =>
    subst s
    have nil : N.arcs = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ⟨i,j⟩ t
      have eq := Subsingleton.elim j i
      subst j
      exact h.2.2.2.1 i (.single t)
    simp [Subsingleton.elim v N.root,InDegree,OutDegree,nil]
  split
  next e => exact e.symm ▸ (show N.InDegree N.root = 0 ∧
    (N.OutDegree N.root = 0 ∨ N.OutDegree N.root = 2) from ⟨hv.1,.inr hv.2.1⟩)
  next ne => exact hv.2.2 v ne

lemma deg_bound (h : Binary N) (v : Fin s) :
    N.InDegree v ≤ 2 ∧ N.OutDegree v ≤ 2 ∧ N.InDegree v + N.OutDegree v ≤ 3 ∧
      (N.InDegree v = 2 → N.OutDegree v = 1) := by
  have hv := degrees h v
  split at hv <;> omega

lemma join_iff (h : Binary N) (v : Fin s) : Join N.Arc v ↔ N.Reticulation v := by
  have le := (deg_bound h v).1
  rw [Join,one_iff,← indeg_pred,Reticulation]
  omega

lemma mass_eq (h : Binary N) : mass N.Arc = ReticulationCount N := by
  classical
  unfold mass ReticulationCount
  congr 1
  ext v
  simp [join_iff h]

lemma graph (h : Binary N) : Real N.Arc N.root N.label := by
  refine ⟨⟨h.2.2.2.1,fun u _ _ => h.2.2.1 u,?_,?_,?_⟩,
    fun i => h.2.2.1 _,?_,?_,h.1⟩
  · exact fun v => two_of_card ((indeg_pred N v) ▸ (deg_bound h v).1)
  · exact fun v => two_of_card ((outdeg_pred N v) ▸ (deg_bound h v).2.1)
  · intro v j
    rw [one_iff,← outdeg_pred]
    exact ((deg_bound h v).2.2.2 ((join_iff h v).mp j)).le
  · intro i v e
    have zero := (h.2.1 _).mpr ⟨i,rfl⟩
    rw [outdeg_pred] at zero
    exact (card_pos.mpr (show (region (N.Arc (N.label i))).Nonempty from
      ⟨v,mem_region.mpr e⟩)).ne' zero
  intro i
  have zero := (h.2.1 _).mpr ⟨i,rfl⟩
  have b := deg_bound h (N.label i)
  rw [one_iff,← indeg_pred]
  omega

open scoped Classical

lemma vertexCount [Fintype X] (h : Binary N) :
    s + 1 = 2 * Fintype.card X + 2 * ReticulationCount N := by
  have leaf_card : (univ.filter (fun v => N.OutDegree v = 0)).card = Fintype.card X := by
    have eq : univ.filter (fun v => N.OutDegree v = 0) = univ.image N.label := by
      ext v
      simp [h.2.1]
    rw [eq,card_image_of_injective _ h.1,card_univ]
  have input : ∑ v, N.InDegree v = N.arcs.card := by
    simpa [InDegree] using (sum_fiberwise N.arcs Prod.snd (fun _ => 1 : _ → ℕ))
  have output : ∑ v, N.OutDegree v = N.arcs.card := by
    simpa [OutDegree] using (sum_fiberwise N.arcs Prod.fst (fun _ => 1 : _ → ℕ))
  have point (v : Fin s) :
      N.InDegree v + 1 + (if v = N.root then 1 else 0) =
      N.OutDegree v + (if N.OutDegree v = 0 then 2 else 0) + (if N.Reticulation v then 2 else 0) := by
    have p := degrees h v
    unfold Reticulation
    split at p <;> split_ifs <;> omega
  have eq := sum_congr (s₁:=univ) rfl (fun v _ => point v)
  simp only [sum_add_distrib,input,output,← sum_filter,sum_const,leaf_card] at eq
  have root : (univ.filter (fun v => v = N.root)) = {N.root} := by ext;simp
  simp [root] at eq
  have cc : (univ.filter N.Reticulation).card = ReticulationCount N := rfl
  rw [cc] at eq
  omega

lemma Binary.nonempty (h : Binary N) : Nonempty X := by
  obtain ⟨v,_,maximal⟩ := exists_max_image univ (depth N.Arc) (mem_univ N.root |> fun h => ⟨_,h⟩)
  have zero : N.OutDegree v = 0 := by
    rw [outdeg_pred,card_eq_zero]
    exact eq_empty_of_forall_notMem fun w hw =>
      (depth_inc (graph h).dag (mem_region.mp hw)).not_ge (maximal w (mem_univ w))
  exact ((h.2.1 _).mp zero).elim fun i _ => ⟨i⟩

end ReflectiveLevel
