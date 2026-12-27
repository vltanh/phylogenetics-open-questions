module

public import QuartetBlob.Pivot
public import QuartetBlob.Avoid
public import QuartetBlob.Tally
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {s : Support n} {a b c d : Gap n}

lemma opposite_rows (h : Turn a b c d) (p : displayed s a b c d) (q : displayed s a d c b) :
    Opposite (displayed s) a c := by
  obtain ⟨u,v,w,x,y,z⟩ := spaced h
  exact ⟨b,d,u,v,w,x,y,z,p,q⟩

lemma far_left (rob : Robust s) (ac : a ≠ c) (nn : ¬ Near a c)
    (h : displayed s a (nextGap a) c (predecessor a)) : Opposite (displayed s) a c := by
  classical
  obtain ⟨low,high,p,q⟩ := extremes ac nn
  let A := univ.filter (fun g => key a g ∈ s ∧ 1 < between a g ∧ between a g ≤ between a c)
  have mem (g) : g ∈ A ↔ key a g ∈ s ∧ 1 < between a g ∧ between a g ≤ between a c := by
    simp [A]
  have ane : A.Nonempty := by
    obtain ⟨e,he,y⟩ := h
    obtain ⟨g,rfl,m,u⟩ := left_hit high (rob.1 _ he) y
    exact ⟨g,(mem _).mpr ⟨he,low ▸ m,u⟩⟩
  obtain ⟨g,hg,largest⟩ := A.exists_max_image (between a) ane
  obtain ⟨hs,hg1,hg2⟩ := (mem _).mp hg
  have pred := rank_pred (show 0 < between a g by omega)
  have t : Turn a (predecessor g) c (predecessor a) := by unfold Turn; omega
  obtain ⟨e,he,other,hits⟩ := rob.2 _ _ _ _ t (key a g)
  rcases hits with hit|hit
  · obtain ⟨u,rfl,m,v⟩ := left_hit high (rob.1 _ he) hit
    have bound := largest u ((mem u).mpr ⟨he,by omega,v⟩)
    have eq := rank_inj (show between a u = between a g by omega)
    exact False.elim (other (eq ▸ rfl))
  exact opposite_rows t ⟨_,hs,left_make high (by omega) hg2⟩ ⟨e,he,hit⟩

lemma far_right (rob : Robust s) (ac : a ≠ c) (nn : ¬ Near a c)
    (h : displayed s a (predecessor a) c (nextGap a)) : Opposite (displayed s) a c := by
  classical
  obtain ⟨low,high,p,q⟩ := extremes ac nn
  let A := univ.filter (fun g => key (nextGap a) g ∈ s ∧ between a c < between a g)
  have mem (g) : g ∈ A ↔ key (nextGap a) g ∈ s ∧ between a c < between a g := by simp [A]
  have ane : A.Nonempty := by
    obtain ⟨e,he,y⟩ := h
    have pa : predecessor a ≠ a := rank_pos.mp (by omega)
    obtain ⟨g,rfl,m,_⟩ := right_hit pa p (rob.1 _ he) y
    exact ⟨g,(mem _).mpr ⟨he,m⟩⟩
  obtain ⟨g,hg,smallest⟩ := A.exists_min_image (between a) ane
  obtain ⟨hs,hg1⟩ := (mem _).mp hg
  have t : Turn a (nextGap a) c g := by unfold Turn; omega
  obtain ⟨e,he,other,hits⟩ := rob.2 _ _ _ _ t (key (nextGap a) g)
  rcases hits with hit|hit
  · exact opposite_rows t ⟨e,he,hit⟩ ⟨_,hs,right_make p hg1 le_rfl⟩
  have ga : g ≠ a := rank_pos.mp (by omega)
  obtain ⟨u,rfl,m,v⟩ := right_hit ga p (rob.1 _ he) hit
  have bound := smallest u ((mem u).mpr ⟨he,m⟩)
  have eq := rank_inj (show between a u = between a g by omega)
  exact False.elim (other (eq ▸ rfl))

theorem circular_neighbors (s : Support n) (rob : Robust s) (a c : Gap n) :
    neighbors (displayed s) a c ↔ Near a c := by
  constructor
  · rintro ⟨ac,h⟩
    by_contra nn
    obtain ⟨low,high,p,q⟩ := extremes ac nn
    have t : Turn a (nextGap a) c (predecessor a) := by unfold Turn; omega
    obtain ⟨e,he,_,d⟩ := rob.2 _ _ _ _ t (a,c)
    rcases d with l|r
    · exact h (far_left rob ac nn ⟨e,he,l⟩)
    exact h (far_right rob ac nn ⟨e,he,r⟩)
  rintro h
  refine ⟨h.1,?_⟩
  rintro ⟨b,d,_,_,_,_,_,_,⟨e,he,p⟩,⟨f,hf,q⟩⟩
  exact neighbors_cannot_cross h (rob.1 _ he) (rob.1 _ hf) p q

variable [NeZero n]

theorem polygon_robust {P : Drawing} {k : ℕ} (hP : Polygon n P k) :
    Robust (imageSet n P) := by
  refine ⟨nontriv_support _,?_⟩
  intro a b c d h f
  obtain ⟨w,wf⟩ := avoid_one_split hP f
  obtain ⟨e,he,u⟩ := switching_resolves hP w h
  exact ⟨e,mem_imageSet.mpr ⟨w,he⟩,by rintro rfl; exact wf he,u⟩

theorem polygon_order {P : Drawing} {k : ℕ} (hP : Polygon n P k) (a c : Gap n) :
    neighbors (fromChoices P) a c ↔ Near a c := by
  have eq : (fromChoices P : Oracle (Gap n)) = displayed (imageSet n P) := by
    funext a b c d
    exact propext (projection_support P _ _ _ _)
  rw [eq]
  exact circular_neighbors _ (polygon_robust hP) a c

end QuartetBlobProof
