module

public import EdgeMuConsensus.Summary

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

variable {X : Type*} {O : Finset (Vec X)} {u v a b h g : Vec X}
  {p : Tag → Vec X → ℚ} {s t : Table X}

variable {s' t' : Table X}

lemma pair_summary (pr : LocalPrice O p) (hh : agrees O h g) (k : Link)
    (l : summary O s s') (r : summary O t t') :
    summary O (combine h (joinPair p h k) s t) (combine g (joinPair p g k) s' t') := by
  constructor
  · intro w hw
    obtain ⟨x,hx,y,hy,e,rfl⟩ := mem_combine.mp hw
    have he := compat_transfer (same_symm hh) (u := x.1) (v := y.1) rfl rfl e
    refine mem_combine.mpr ⟨x,l.1 hx,y,r.1 hy,he,?_⟩
    unfold joinPair
    rw [same_bill pr hh rfl rfl he]
  · intro w hw
    obtain ⟨x,hx,y,hy,e,rfl⟩ := mem_combine.mp hw
    obtain ⟨a,ha,⟨ex,lx⟩⟩ := l.2 x hx
    obtain ⟨b,hb,⟨ey,ly⟩⟩ := r.2 y hy
    refine ⟨_,mem_combine.mpr ⟨a,ha,b,hb,compat_transfer hh ex ey e,rfl⟩,
      disjoint_merge O _ _ _ _ ex ey e.1,?_⟩
    simp only [joinPair,same_bill pr hh ex ey e k]
    exact add_le_add (add_le_add lx ly) le_rfl

lemma gall_repr {z w x a y b : Entry X} (pr : LocalPrice O p)
    (hz : represents O z w) (hx : represents O x a) (hy : represents O y b)
    (c : compatible z.1 x.1 y.1) :
    represents O (joinGall p z x y) (joinGall p w a b) := by
  have h : apart (z.1 + z.1) (x.1 + y.1) := by
    intro i
    exact (c.2 i).imp_left (fun h => by simp [h])
  refine ⟨disjoint_merge O _ _ _ _ (double_exit _ _ _ hz.1)
    (disjoint_merge _ _ _ _ _ hx.1 hy.1 c.1) h,?_⟩
  simp only [joinGall,pr .tree _ _ hz.1,pr .hybrid _ _ hz.1]
  exact add_le_add (add_le_add (add_le_add (add_le_add hz.2 hx.2) hy.2) le_rfl) le_rfl

theorem plan_replacement {X : Type*} (O : Finset (Vec X)) (p : Tag → Vec X → ℚ)
    (pr : LocalPrice O p) (d : Plan X) (h g : Vec X) (hh : agrees O h g) :
    summary O (evaluate p id d h) (evaluate p (thin O) d g) := by
  induction d generalizing h g with
  | nil => exact summary_id O _
  | tip i => exact summary_id O _
  | choice a b iha ihb =>
    simp only [evaluate,id_eq]
    exact summary_trans (summary_union (iha _ _ hh) (ihb _ _ hh)) (thin_exact _ _).1
  | pair k a b iha ihb =>
    simp only [evaluate,id_eq]
    exact summary_trans (pair_summary pr hh k (iha 0 0 rfl) (ihb _ _ hh)) (thin_exact _ _).1
  | gall r a b ihr iha ihb =>
    simp only [evaluate,id_eq]
    refine summary_trans ?_ (thin_exact _ _).1
    have left := ihr 0 0 rfl
    constructor
    · intro v hv
      obtain ⟨w,hw,hc⟩ := mem_biUnion.mp hv
      obtain ⟨x,hx,y,hy,e,rfl⟩ := mem_combine.mp hc
      exact mem_biUnion.mpr ⟨w,left.1 hw,mem_combine.mpr
        ⟨x,(iha _ _ rfl).1 hx,y,(ihb _ _ rfl).1 hy,e,rfl⟩⟩
    · intro v hv
      obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hv
      obtain ⟨x,hx,y,hy,e,rfl⟩ := mem_combine.mp hc
      obtain ⟨w,hw,ew⟩ := left.2 z hz
      obtain ⟨i,hi,ei⟩ := (iha _ _ ew.1).2 x hx
      obtain ⟨j,hj,ej⟩ := (ihb _ _ ew.1).2 y hy
      have hd := compat_transfer ew.1 ei.1 ej.1 e
      exact ⟨_,mem_biUnion.mpr ⟨w,hw,mem_combine.mpr ⟨i,hi,j,hj,hd,rfl⟩⟩,
        gall_repr pr ew ei ej e⟩

theorem joint_optimum {X I : Type*} [Fintype I] (O : Finset (Vec X))
    (w : I → ℚ) (input : I → Tag → Vec X → ℕ) (d : Plan X)
    (hn : (evaluate (tariff O w input) id d 0).Nonempty) :
    let p := tariff O w input
    ∃ z ∈ evaluate p (thin O) d 0, z ∈ evaluate p id d 0 ∧
      ∀ x ∈ evaluate p id d 0, finalCost p z ≤ finalCost p x := by
  intro p
  have pr : LocalPrice O p := tariff_local _ _ _
  have he := plan_replacement O p pr d 0 0 rfl
  obtain ⟨x,hx,hmin⟩ := (evaluate p id d 0).exists_min_image (finalCost p) hn
  obtain ⟨z,hz,⟨hv,hl⟩⟩ := he.2 x hx
  refine ⟨z,hz,he.1 hz,fun y hy => le_trans ?_ (hmin y hy)⟩
  unfold finalCost
  rw [pr .root _ _ hv]
  exact add_le_add hl le_rfl

end EdgeMuConsensusProof
