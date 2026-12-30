module

public import RobustOrientations.Main
public import Mathlib

public section

namespace RobustOrientations
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]

private theorem target_range (n k r : ℕ) (hr : r < n + 1)
    (F : Finset (SubEdge E n)) (hf : F.card = (n + 1)*k + r) :
    ∃ A : Finset E, A.card = k ∧ fullPaths n F ⊆ A ∧ A ⊆ F.image Prod.fst ∧
      (r ≠ 0 → ∃ e ∈ F.image Prod.fst, e ∉ A) := by
  have hs : fullPaths n F ⊆ F.image Prod.fst := by
    intro e he
    exact mem_image.mpr ⟨(e,0),(mem_fullPaths n F e).mp he 0,rfl⟩
  have hlow : (fullPaths n F).card ≤ k := by
    have h := fullPaths_card n F
    rw [hf,Nat.mul_comm (n+1) k] at h
    have hlt : (fullPaths n F).card * (n+1) < (k+1) * (n+1) := by
      rw [Nat.succ_mul]
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
  have cover : F ⊆ F.image Prod.fst ×ˢ (univ : Finset (Fin (n+1))) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,mem_univ _⟩
  have h := card_le_card cover
  rw [hf,card_product,card_univ,Fintype.card_fin,Nat.mul_comm (n+1) k] at h
  have hup : k ≤ (F.image Prod.fst).card :=
    Nat.le_of_mul_le_mul_right (by exact (Nat.le_add_right _ _).trans h) (by omega)
  obtain ⟨A,hmin,hmax,ha⟩ := exists_subsuperset_card_eq hs hlow hup
  refine ⟨A,ha,hmin,hmax,fun hne => exists_mem_notMem_of_card_lt_card ?_⟩
  rw [ha]
  have hk : k * (n+1) < (F.image Prod.fst).card * (n+1) := by omega
  exact Nat.lt_of_mul_lt_mul_right hk

variable (G : Graph V E) (n : ℕ) (d : E → Bool)

private theorem touched_direction (F : Finset (SubEdge E n))
    (A : Finset E) (hmin : fullPaths n F ⊆ A) (hmax : A ⊆ F.image Prod.fst)
    (e : E) (c : Bool) (h : ∀ i, flip (lift d n) F (e,i) = c) :
    flip d A e = c ∧ (e ∈ F.image Prod.fst → e ∈ A) := by
  by_cases he : e ∈ A
  · obtain ⟨⟨f,i⟩,hi,ef⟩ := mem_image.mp (hmax he)
    change f = e at ef
    subst f
    exact ⟨by simpa [flip,lift,he,hi] using h i,fun _ => he⟩
  · have hn : e ∉ fullPaths n F := fun hfull => he (hmin hfull)
    have hdir := flip_fullPaths_of_uniform n d F e c h
    have hbase : d e = c := by simpa [flip,hn] using hdir
    refine ⟨by simp [flip,he,hbase],?_⟩
    intro hmem
    obtain ⟨⟨f,i⟩,hi,ef⟩ := mem_image.mp hmem
    change f = e at ef
    subst f
    simpa [flip,lift,hi,hbase] using h i

theorem exact_multiple (k : ℕ) :
    ExactlyRobust (subdivide G n) (lift d n) ((n + 1)*k) ↔ ExactlyRobust G d k := by
  constructor
  · intro h A ha
    have r := h (A ×ˢ univ) (by simp [ha,Nat.mul_comm])
    rw [flip_lift_full n d A] at r
    exact (ranked_lift_iff G n _).mp r
  · intro h F hf
    obtain ⟨A,ha,hmin,hmax,_⟩ := target_range n k 0 (by omega) F (by simpa using hf)
    obtain ⟨r,hr⟩ := h A ha
    apply (ranked_subdivide_iff G n _).mpr
    refine ⟨r,fun e => ⟨?_,?_⟩⟩
    · intro low
      have hd := (touched_direction n d F A hmin hmax e false low).1
      simpa [Graph.tail,Graph.head,hd] using hr e
    · intro high
      have hd := (touched_direction n d F A hmin hmax e true high).1
      simpa [Graph.tail,Graph.head,hd] using hr e

theorem exact_remainder (k r : ℕ) (hpos : 0 < r) (hr : r < n+1) :
    ExactlyRobust (subdivide G n) (lift d n) ((n + 1)*k + r) ↔ Spare G d k := by
  constructor
  · intro h A ha e he
    obtain ⟨R,_,hR⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (n+1)))) (n := r) (by simpa using hr.le)
    let F : Finset (SubEdge E n) := (A ×ˢ univ) ∪ ({e} ×ˢ R)
    have hdis : Disjoint (A ×ˢ (univ : Finset (Fin (n+1)))) ({e} ×ˢ R) := by
      apply disjoint_left.mpr
      intro p hp hq
      have hpe : p.1 = e := mem_singleton.mp (mem_product.mp hq).1
      exact he (hpe ▸ (mem_product.mp hp).1)
    have hF : F.card = (n+1)*k+r := by
      unfold F
      rw [card_union_of_disjoint hdis, card_product, card_product]
      simp [ha,hR,Nat.mul_comm]
    obtain ⟨u,hu⟩ := (ranked_subdivide_iff G n _).mp (h F hF)
    refine ⟨u,fun f hfe => ?_⟩
    have uniform (i : Fin (n+1)) : flip (lift d n) F (f,i) = flip d A f := by
      simp only [F,flip,lift,mem_union,mem_product,mem_univ,mem_singleton,hfe,
        and_true,false_and,or_false]
    cases hd : flip d A f
    · simpa [Graph.tail, Graph.head,hd] using (hu f).1 (fun i => (uniform i).trans hd)
    · simpa [Graph.tail, Graph.head,hd] using (hu f).2 (fun i => (uniform i).trans hd)
  · intro h F hf
    obtain ⟨A,ha,hmin,hmax,hextra⟩ := target_range n k r hr F hf
    obtain ⟨e,he,hout⟩ := hextra hpos.ne'
    obtain ⟨u,hu⟩ := h A ha e hout
    apply (ranked_subdivide_iff G n _).mpr
    refine ⟨u,fun f => ⟨?_,?_⟩⟩
    · intro low
      obtain ⟨hd,hused⟩ := touched_direction n d F A hmin hmax f false low
      have hfe : f ≠ e := by rintro rfl; exact hout (hused he)
      simpa [Graph.tail,Graph.head,hd] using hu f hfe
    · intro high
      obtain ⟨hd,hused⟩ := touched_direction n d F A hmin hmax f true high
      have hfe : f ≠ e := by rintro rfl; exact hout (hused he)
      simpa [Graph.tail,Graph.head,hd] using hu f hfe

end RobustOrientations
