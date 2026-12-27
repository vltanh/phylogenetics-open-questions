module
public import GeodesicSharing.Colors
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v c : V} {t i j k l : ℕ}

def Sides (F J : V → Prop) (i j k l : ℕ) :=
  (F {j,k} ∨ F {j,l} ∨ F {k,l}) ∧
  (F {i,j} ∨ F {i,k} ∨ F {i,l} ∨ J {j,k} ∨ J {j,l} ∨ J {k,l})

theorem pair_swap (i j : ℕ) : ({i,j} : V) = {j,i} := by ext;simp [or_comm]

theorem Oct.sides (o : Oct D v c) (h : Coherent D v) (e : c = {i,j,k,l})
    (mt : t ∈ D.coords) (out : t ∉ c)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) :
    Sides (Seen D v c t False) (Seen D v c t True) i j k l := by
  have a : i ∈ c := by simp [e]
  have n : t ≠ i := by rintro rfl;contradiction
  have aux (x) (m : x ∈ D.X) :
      ((i ∉ delta x v) → delta x v ∩ c = {j,k} ∨ delta x v ∩ c = {j,l} ∨ delta x v ∩ c = {k,l}) ∧
      ((i ∈ delta x v) → delta x v ∩ c = {i,j} ∨ delta x v ∩ c = {i,k} ∨ delta x v ∩ c = {i,l}) := by
    have z := gate_cases e inter_subset_right (o.2.2.1 _ m)
    have b : i ∈ delta x v ∩ c ↔ i ∈ delta x v := by simp [a]
    rcases z with k|k|k|k|k|k <;> rw [k] at b ⊢ <;>
      simp only [mem_insert,mem_singleton] at b <;> grind
  have seen (x) (m : x ∈ D.X) (p : Prop) (w : t ∈ delta x v ↔ p) (A : V)
      (f : delta x v ∩ c = A) : Seen D v c t p A := ⟨x,m,w,f⟩
  constructor
  · obtain ⟨x,m,s,r⟩ := h.2 _ mt _ (o.1 a) n
    have u := seen x m False (by simp only [mem_delta];tauto)
    exact ((aux x m).1 (by simp only [mem_delta];tauto)).imp (u _) (Or.imp (u _) (u _))
  obtain ⟨x,m,r⟩ := different D v mt (o.1 a) n
  by_cases p : t ∈ delta x v
  · have u := seen x m True (iff_true_intro p)
    exact .inr (.inr (.inr (((aux x m).1 (by tauto)).imp (u _) (Or.imp (u _) (u _)))))
  have u := seen x m False (iff_false_intro p)
  rcases (aux x m).2 (by tauto) with z|z|z
  · exact .inl (u _ z)
  · exact .inr (.inl (u _ z))
  exact .inr (.inr (.inl (u _ z)))

set_option maxHeartbeats 1400000 in
theorem hexagon (F J : V → Prop) (i j k l : ℕ)
    (h : Sides F J i j k l) (b : Sides F J j i k l)
    (d : Sides F J k i j l) (e : Sides F J l i j k)
    (a1 : F {i,j} ∨ J {i,j}) (a2 : F {i,k} ∨ J {i,k}) (a3 : F {i,l} ∨ J {i,l})
    (a4 : F {j,k} ∨ J {j,k}) (a5 : F {j,l} ∨ J {j,l}) (a6 : F {k,l} ∨ J {k,l})
    (r1 : CrossRule F J {i,j} {k,l} {i,k} {i,l} {j,k} {j,l})
    (r2 : CrossRule F J {i,k} {j,l} {i,j} {i,l} {k,j} {k,l})
    (r3 : CrossRule F J {i,l} {j,k} {i,j} {i,k} {l,j} {l,k})
    (s1 : CrossRule J F {i,j} {k,l} {i,k} {i,l} {j,k} {j,l})
    (s2 : CrossRule J F {i,k} {j,l} {i,j} {i,l} {k,j} {k,l})
    (s3 : CrossRule J F {i,l} {j,k} {i,j} {i,k} {l,j} {l,k}) :
    (F {i,j} ∨ F {i,k} ∨ F {i,l}) ∧
    ¬((J {i,j} ∨ J {i,k} ∨ J {i,l}) ∧ (J {j,k} ∨ J {j,l} ∨ J {k,l})) := by
  simp only [Sides,CrossRule,Sparse,pair_swap j i,pair_swap k i,pair_swap k j,
    pair_swap l i,pair_swap l j,pair_swap l k] at *
  grind only

end GeodesicSharing
