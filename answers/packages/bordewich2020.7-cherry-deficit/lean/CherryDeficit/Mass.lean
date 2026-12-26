module
public import CherryDeficit.Expand
@[expose] public noncomputable section
namespace CherryDeficit
open List

variable {D : Diagram} {X : Finset ℕ} {x y : ℕ}

theorem edge_swap (x y) : edge x y = edge y x := by simp [edge,min_comm,max_comm]

theorem edge_inj (x) : Function.Injective (edge x) := by
  intro y z e
  simp only [edge,Prod.mk.injEq] at e
  omega

theorem edge_eq {a b} (h : edge x y = edge a b) :
    x = a ∧ y = b ∨ x = b ∧ y = a := by
  simp only [edge,Prod.mk.injEq] at h
  omega

theorem multiplicity (h : Valid X D) (mx : x ∈ X) (my : y ∈ X) (n : x ≠ y) :
    (diagramEdges D).count (edge x y) = (D.slots x).count y + (D.slots y).count x := by
  rw [diagramEdges,count_flatMap,←List.sum_toFinset _ h.1,h.2.1]
  have aux (u) :
      (map (edge u) (D.slots u)).count (edge x y) =
      (if u = x then (D.slots x).count y else 0) +
      (if u = y then (D.slots y).count x else 0) := by
    by_cases a : u = x
    · subst u
      simp [n,count_map_of_injective _ _ (edge_inj _)]
    by_cases b : u = y
    · subst u
      rw [edge_swap x y, count_map_of_injective _ _ (edge_inj _)]
      simp [a]
    rw [ite_eq_right a,ite_eq_right b,Nat.zero_add,count_eq_zero]
    rintro m
    obtain ⟨w,_,e⟩ := mem_map.mp m
    exact (edge_eq e).elim (fun p => a p.1) (fun p => b p.1)
  simp only [Function.comp_apply,aux,Finset.sum_add_distrib,Finset.sum_ite_eq',mx,my,ite_true]

theorem orientation_unique {X : Finset ℕ} {D E : Diagram} (hD : Valid X D) (hE : Valid X E)
    (hroot : D.order.head? = E.order.head?) (h : (diagramEdges D).Perm (diagramEdges E)) :
    ∀ u ∈ X, ∀ v ∈ X, (D.slots u).count v = (E.slots u).count v := by
  have aux (v) (m : v ∈ X) : ∀ u ∈ X, (D.slots u).count v = (E.slots u).count v := by
    induction v using WellFounded.induction (measure (fun v => D.order.idxOf v)).wf with
    | h v ih =>
      have le (u) (p : u ∈ X) : (D.slots u).count v ≤ (E.slots u).count v := by
        by_cases a : v ∈ D.slots u
        · have lt := (hD.2.2.1 u p _ a).2
          have n : u ≠ v := by rintro rfl; omega
          have b := h.count_eq (edge u v)
          rw [multiplicity hD p m n,multiplicity hE p m n,ih u lt p v m] at b
          omega
        rw [count_eq_zero.mpr a]
        exact Nat.zero_le _
      apply (Finset.sum_eq_sum_iff_of_le le).mp
      rw [hD.2.2.2 v m,hE.2.2.2 v m,hroot]
  exact fun u p v q => aux v q u p

theorem edge_length (hn : 2 ≤ X.card) (h : Valid X D) :
    (diagramEdges D).length = 2*(X.card-1) := by
  obtain ⟨r,hd⟩ := head_exists hn h
  have mr := (valid_mem h).mp (mem_of_mem_head? hd)
  have aux (u) (mu : u ∈ X) : (D.slots u).length = ∑ v ∈ X, (D.slots u).count v := by
    rw [←sum_toFinset_count_eq_length]
    apply Finset.sum_subset
    · exact fun z m => (h.2.2.1 _ mu z (mem_toFinset.mp m)).1
    exact fun z _ m => count_eq_zero.mpr (fun e => m (mem_toFinset.mpr e))
  simp only [diagramEdges,length_flatMap,length_map]
  rw [←List.sum_toFinset _ h.1,h.2.1]
  rw [Finset.sum_congr rfl aux,Finset.sum_comm,←Finset.add_sum_erase _ _ mr,h.2.2.2 _ mr,hd,
    ite_eq_left rfl,zero_add]
  have c : ∀ v ∈ X.erase r, (∑ u ∈ X, (D.slots u).count v) = 2 := by
    intro v hv
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hv
    rw [h.2.2.2 _ m,hd,ite_eq_right (fun e => ne (Option.some.inj e).symm)]
  rw [Finset.sum_congr rfl c,Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem mr,mul_comm]

theorem subperm_completion {α : Type} {l r : List α} (h : l <+~ r) :
    ∃ z, r.Perm (l ++ z) := by
  obtain ⟨s,u,p⟩ := subperm_iff.mp h
  suffices ∃ z, s.Perm (l ++ z) by
    obtain ⟨z,e⟩ := this
    exact ⟨z,u.symm.trans e⟩
  clear u h
  induction p with
  | slnil => exact ⟨[],.nil⟩
  | cons x _ ih =>
    obtain ⟨z,e⟩ := ih
    exact ⟨x::z,(e.cons x).trans perm_middle.symm⟩
  | cons_cons x _ ih =>
    obtain ⟨z,e⟩ := ih
    exact ⟨z,e.cons x⟩

end CherryDeficit
