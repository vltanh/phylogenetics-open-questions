module
public import StackOrientation.Build
import StackOrientation.Cut
@[expose] public noncomputable section
namespace StackOrientation
open Finset

def crown (L : ℕ) : Finset Arc :=
  ((Icc 0 (4*L-2)) ×ˢ (Icc 0 (4*L-2))).filter fun a =>
    (a.1 < L-1 ∧ (a.2 = 2*a.1+1 ∨ a.2 = 2*a.1+2)) ∨
    (L-1 ≤ a.1 ∧ a.1 ≤ 3*L-2 ∧ a.2 = a.1+L) ∨
    (L-1 ≤ a.1 ∧ a.1 < 2*L-2 ∧ a.2 = a.1+L+1) ∨
    (a.1 = 2*L-2 ∧ a.2 = 2*L-1)

variable {L : ℕ} (hl : 2 ≤ L)
include hl

theorem crown_in (v) (hv : v ∈ Icc 0 (4*L-2)) :
    (parents (crown L) v).card =
      if v = 0 then 0 else if 2*L-1 ≤ v ∧ v ≤ 3*L-2 then 2 else 1 := by
  simp only [mem_Icc] at hv
  split
  · apply in_none
    intro u; simp [crown]; omega
  split
  · by_cases first : v = 2*L-1
    · apply in_two (x:=L-1) (y:=2*L-2) (by omega)
      intro u; simp [crown]; omega
    apply in_two (x:=v-L) (y:=v-L-1) (by omega)
    intro u; simp [crown]; omega
  by_cases low : v ≤ 2*L-2
  · apply in_one (x:=(v-1)/2)
    intro u; simp [crown]; omega
  apply in_one (x:=v-L)
  intro u; simp [crown]; omega

theorem crown_out (v : ℕ) :
    outdeg (crown L) v =
      if v ≤ 2*L-2 then 2 else if v ≤ 3*L-2 then 1 else 0 := by
  split
  · by_cases front : v < L-1
    · apply out_two (x:=2*v+1) (y:=2*v+2) (by omega)
      intro w; simp [crown]; omega
    by_cases last : v = 2*L-2
    · apply out_two (x:=3*L-2) (y:=2*L-1) (by omega)
      intro w; simp [crown]; omega
    apply out_two (x:=v+L) (y:=v+L+1) (by omega)
    intro w; simp [crown]; omega
  split
  · apply out_one (x:=v+L)
    intro w; simp [crown]; omega
  apply out_none
  intro w; simp [crown]; omega

theorem crown_pattern : Pattern (4*L-2) (crown L) := by
  refine ⟨by omega,?_,?_,?_,?_,⟨4*L-2,by simp; omega,?_⟩,?_⟩
  · rintro ⟨u,v⟩ h; simp [crown] at h ⊢; omega
  · intro v; simp [crown]; omega
  · simp [crown]; omega
  · intro v hv
    simp only [mem_Icc] at hv
    rw [crown_in hl v (by simp; omega),crown_out hl]
    split_ifs <;> omega
  · rw [crown_out hl]; split_ifs <;> omega
  rintro ⟨u,v⟩ h
  obtain ⟨b,c⟩ := mem_product.mp (mem_filter.mp h).1
  rw [crown_in hl _ b,crown_in hl _ c]
  simp [crown] at h ⊢
  split_ifs <;> omega

omit hl

theorem sharp_cut (L : ℕ) (hL : 2 ≤ L) :
    ∃ (G : Graph) (e : Arc) (r : ℕ) (A : Finset Arc) (P : Finset ℕ),
      Binary G ∧ (leaves G).card = L ∧ e ∈ G.edges ∧ r ∉ G.vertices ∧
      oriented (split G e r) r A ∧ «stacks» A = 0 ∧ Ideal A P ∧ cut A P = 2*L := by
  let P := Icc 0 (2*L-2)
  have p := crown_pattern hL
  let F := Icc (L-1) (2*L-2)
  refine ⟨_,(1,2),0,crown L,P,p.binary,?_,mem_insert_self ..,by simp [base],p.orient,
    p.zero_stacks,?_,?_⟩
  · have eq : leaves (base (4*L-2) (crown L)) = Icc (3*L-1) (4*L-2) := by
      ext v
      rw [p.leaf_iff,crown_out hL]
      simp only [mem_Icc]
      split_ifs <;> simp <;> omega
    rw [eq,Nat.card_Icc]
    omega
  · intro a ha h
    have := p.rise _ ha
    simp [P] at h ⊢
    omega
  have fromF (a) (h : a ∈ crown L) : a.1 ∈ P ∧ a.2 ∉ P ↔ a.1 ∈ F := by
    simp [crown] at h
    simp [P,F]
    omega
  have t := collect_by (crown L) F Prod.fst (fun _ => 1)
  have step (u) (hu : u ∈ F) : (∑ _a ∈ crown L with _a.1 = u, (1:ℕ)) = 2 := by
    simp [F] at hu
    simpa [outdeg] using (crown_out hL u).trans (ite_eq_left hu.2)
  rw [sum_congr rfl step] at t
  rw [cut,filter_congr fromF]
  simp only [sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id] at t
  rw [←t]
  unfold F
  rw [Nat.card_Icc]
  omega

end StackOrientation
