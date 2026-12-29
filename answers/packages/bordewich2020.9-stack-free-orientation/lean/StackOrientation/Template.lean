module
public import StackOrientation.Gates
@[expose] public noncomputable section
namespace StackOrientation

variable {C : Type} {σ : Equiv.Perm (Occ C)} {pos : Occ C → Bool}
    {N : ℕ} {index : Pin C ≃ Fin N} {src : Mark} {F : Feed}
    {R : Occ C → RingData} {K : C → ClauseData}

theorem feed_forced (h : send N index src F R) (p : Pin C) :
    (F (index p).val 1).1 < (R p.1 (if p.2 then 1 else 0)).1 := by
  have a (i : ℕ) (hi : i < N) : (previous src F i).1 < (F i 0).1 := by
    induction i with
    | zero => simpa [previous] using h.1
    | succ k ih =>
      have small : k < N := by omega
      have g := (triangle_flow (h.2 ⟨k,small⟩) (ih small)).2
      simpa [previous,hi] using g
  simpa using (triangle_flow (h.2 (index p)) (a _ (index p).isLt)).1

theorem first_pair (h : route σ pos N index src F R K) (i : Occ C) :
    (R i 0).2 ≠ (R i 1).2 ∧ (R i 0).1 < (R (σ.symm i) 3).1 ∧
      (R i 1).1 < (R i 2).1 :=
  paired_input (h.2.1 i).1 (h.2.1 i).2.1 (feed_forced h.1 (i,false))
    (feed_forced h.1 (i,true))

theorem second_pair (h : route σ pos N index src F R K) (i : Occ C) :
    (R i 2).2 ≠ (R i 3).2 ∧ (output (R i) (pos i)).1 <
      (K i.1 (Fin.castSucc (Fin.castSucc i.2))).1 := by
  have g := paired_input (h.2.1 i).2.2.1 (h.2.1 i).2.2.2 (first_pair h i).2.2
    (by simpa using (first_pair h (σ i)).2.1)
  refine ⟨g.1,?_⟩
  cases e : pos i
  · simpa [output,e] using g.2.2
  simpa [output,e] using g.2.1

theorem ring_bound (h : route σ pos N index src F R K) (i : Occ C) :
    (R i 1).2.toNat ≤ (R i 3).2.toNat ∧ (R i 3).2.toNat ≤ (R (σ i) 1).2.toNat := by
  have a := (first_pair h (σ i)).1
  have b := (second_pair h i).1
  have c := (stack_limit (h.2.1 i).2.1).2.2
  have d := (stack_limit (h.2.1 i).2.2.2).1
  have add (x y : Bool) (e : x ≠ y) : x.toNat+y.toNat = 1 := by
    cases x <;> cases y <;> simp_all
  have := add _ _ a
  have := add _ _ b
  omega

theorem ring_constant [Fintype C] (h : route σ pos N index src F R K) (i : Occ C) :
    (R i 1).2 = (R (σ i) 1).2 ∧ (R i 1).2 = (R i 3).2 := by
  let v := fun j => (R j 1).2.toNat
  have le (j) : v j ≤ v (σ j) := (ring_bound h j).1.trans (ring_bound h j).2
  have eq : v i = v (σ i) := by
    by_contra ne
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (f:=v) (g:=fun j => v (σ j))
      (fun j _ => le j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le _) ne⟩
    exact lt.ne (Equiv.sum_comp σ v).symm
  have inj (x y : Bool) (f : x.toNat = y.toNat) : x = y := by cases x <;> cases y <;> simp_all
  have z := ring_bound h i
  unfold v at eq
  exact ⟨inj _ _ eq,inj _ _ (by omega)⟩

theorem route_sound [Fintype C] (h : route σ pos N index src F R K) : sat σ pos := by
  refine ⟨fun i => (R i 1).2,fun i => (ring_constant h i).1,?_⟩
  have read (i) (k : (output (R i) (pos i)).2 = false) : (R i 1).2 = pos i := by
    rw [(ring_constant h i).2]
    have e := (second_pair h i).1
    cases a : pos i <;> simp [output,a] at k ⊢
    · exact k
    rw [k] at e
    cases b : (R i 3).2 <;> simp_all
  intro j
  rcases ends_or (h.2.2 j) (second_pair h (j,0)).2 (second_pair h (j,1)).2
      (second_pair h (j,2)).2 with g|g|g
  · exact ⟨0,read _ g⟩
  · exact ⟨1,read _ g⟩
  exact ⟨2,read _ g⟩
end StackOrientation
