module

public import QuartetBlob.Fan
public import QuartetBlob.Pivot
public import QuartetBlob.Avoid

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable [NeZero n]

lemma fan_show {cap k : ℕ} (hn : 4 ≤ n) (hc : FullRange n cap)
    {P : Drawing} (r : Region cap 1 cap P k) (f : Fan cap P) (w : Switch) :
    imageAt n w (insert (0,cap) ({(0,1)} ∪ P)) = cycleSplits (pos n (lift w 1)) := by
  ext e
  classical
  rw [mem_imageAt]
  simp only [cycleSplits,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,p⟩
    refine ⟨p,?_⟩
    simp only [mem_insert,mem_union,mem_singleton] at hd
    rcases hd with rfl|rfl|hd
    · have hi := lifting w cap
      have q := (region_key _ _ (lift_mono w (Nat.zero_le cap))
        (lift_upper w hc le_rfl)).mp p
      have lo := lifting w 0
      unfold FullRange at hc
      omega
    · exact (one_of_two (show face n w (0,1) = face n w (0,1) from rfl)).2
        |>.imp Eq.symm Eq.symm
    rcases f.1 d hd with h|h
    · rw [←h]
      exact (one_of_two (show face n w d = face n w d from rfl)).1.imp Eq.symm Eq.symm
    have width := border_width w h
    obtain ⟨_,lt,le,_⟩ := (segment_bounds r).2 d hd
    have q := (region_key _ _ (lift_mono w lt.le) (lift_upper w hc le)).mp p
    omega
  rintro ⟨ne,y⟩
  obtain ⟨g,_,rfl⟩ := key_get ne y
  have lo := lifting w 1
  have hp := pos_values (lift w 1) (show lift w 1 ≤ n by omega)
  have gt : 0 < g.val := by
    simp only [nontrivial,key,min_def,max_def] at ne
    unfold Gap at *
    split_ifs at ne <;> omega
  have vw : 2*g.val ≤ cap := by unfold FullRange at hc; omega
  have lab : lift w (2*g.val) = g.val := by
    have := lifting w (2*g.val)
    omega
  exact ⟨⟨(1,2*g.val),mem_insert_of_mem (mem_union_right _ (f.2 _ gt vw)),
    by simp [face,lab,pos,g.isLt]⟩,ne⟩

theorem every_hybrid_set (hn : 4 ≤ n) (H : Finset ℕ) (root : 0 ∈ H) (inside : ∀ i ∈ H, i < n) :
    ∃ P k, Polygon n P k ∧ hybrids P = H ∧
      ∀ w, imageAt n w P = cycleSplits (pos n (lift w 1)) := by
  obtain ⟨cap,k,P,hc,r,f,h⟩ := fan_exists hn H inside
  have left : Region cap 0 1 {(0,1)} 1 := Region.border (Or.inl rfl)
  have whole := Region.join left r (Or.inr (Or.inr ⟨rfl,rfl⟩))
  refine ⟨_,_,⟨_,hc,whole⟩,?_,fan_show hn hc r f⟩
  rw [hybrid_union r]
  ext i
  rw [mem_union,hybrid_side,h]
  by_cases eq : i=0
  · subst i
    simp [root]
  simp [show 2*i ≠ 0 by omega,show 0 < i by omega]

end QuartetBlobProof
