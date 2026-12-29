module

public import QuartetBlob.PanelKeys

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {q i n m cap k : ℕ} {P : Drawing} {b : ℕ → Bool}

variable [NeZero n]

omit [NeZero n] in
lemma gap_access (h : Fit q n) (p : 0 < q) (g : Gap n) (lo : 0 < g.val) :
    ∃ i < q, ∃ v, (1,v) ∈ frame q n ∧
      ∀ w : Switch, w (handle i) = false → lift w v = g.val := by
  have r : (1,2) ∈ scaffold q := by
    generalize q = a
    induction a with
    | zero => simp [scaffold]
    | succ a ih => exact mem_union_left _ ih
  have up := g.isLt
  unfold Fit at h
  by_cases sm : g.val = 1
  · exact ⟨0,p,2,by simp [frame,r],fun w _ => gap_project w _ _ (by omega)⟩
  by_cases high : 2*q+2 < g.val
  · have extra : n ≠ 2*q+3 := by omega
    exact ⟨0,p,4*q+6,by simp [frame,pad,extra],fun w _ => gap_project w _ _ (by omega)⟩
  by_cases even : g.val%2 = 0
  · have a : g.val/2-1 ≤ q := by omega
    exact ⟨0,p,4*(g.val/2-1)+4,by simp [frame,front_mem a],fun w _ =>
      gap_project w _ _ (by omega)⟩
  have e : g.val/2-1 < q := by omega
  refine ⟨_,e,_,by exact mem_insert_of_mem (mem_union_right _
      (mem_union_left _ (handle_mem e))),?_⟩
  intro w t
  rw [tip_control,t];simp;omega

lemma press (h : Fit q n) (p : 0 < q) (b : ℕ → Bool) {e : Key n} (w : Switch)
    (v : e ∈ imageAt n w (panels q n b)) :
    (∃ i < q, ∀ z : Switch, z (handle i) = true → e ∈ imageAt n z (panels q n b)) ∨
    (∃ i < q, ∃ o : Bool, ∀ z : Switch, z 1 = o → z (handle i) = false →
      e ∈ imageAt n z (panels q n b)) := by
  obtain ⟨⟨⟨u,t⟩,m,rfl⟩,ne⟩ := mem_imageAt.mp v
  by_cases d : u = 1
  · subst u
    have a := key_get ne ((one_of_two (show face n w (1,t) = face n w (1,t) from rfl)).1.imp
      Eq.symm Eq.symm)
    obtain ⟨g,_,eg⟩ := a
    have lo : 0 < g.val := by
      have bnd := center_small h w
      rw [eg] at ne
      simp only [nontrivial,key,min_def,max_def] at ne
      unfold Gap at *
      split_ifs at ne <;> omega
    obtain ⟨i,hi,k,r,s⟩ := gap_access h p g lo
    right
    refine ⟨_,hi,w 1,?_⟩
    intro z x y
    rw [mem_imageAt]
    refine ⟨⟨_,mem_union_left _ r,?_⟩,ne⟩
    rw [eg]
    have j : lift z 1 = lift w 1 := by simp [lift,x]
    simp [face,s z y,pos,g.isLt,j]
  left
  rcases mem_union.mp m with f|r
  · exact (d (frame_radial h f ne)).elim
  obtain ⟨i,hi,eq⟩ := mem_image.mp r
  rw [mem_range] at hi
  have g : b i = true := by
    by_contra x
    simp [blade,x] at eq
    exact d eq.1.symm
  rw [g] at eq
  rw [←eq] at ne ⊢
  rw [local_key h hi ((local_value h hi w).mp ne)]
  exact ⟨_,hi,fun z t => (key_bit h hi z b).mpr ⟨g,t⟩⟩


theorem flip_family (q n : ℕ) [NeZero n] (p : 0 < q) (h : 2*q+3 ≤ n ∧ n ≤ 2*q+4) :
    ∃ F : (ℕ → Bool) → Drawing,
      (∀ b, Polygon n (F b) (q+n) ∧ hybrids (F b) = ears q) ∧
      (∀ b i, i < q → ∀ w, privateKey n i ∈ imageAt n w (F b) ↔
           b i = true ∧ w (handle i) = true) ∧
      (∀ b c w, (∀ i < q, w (handle i) = true → b i = c i) →
          imageAt n w (F b) = imageAt n w (F c)) ∧
      (∀ b, ∀ e ∈ imageSet n (F b),
        (∃ i < q, ∀ z : Switch, z (handle i) = true → e ∈ imageAt n z (F b)) ∨
        (∃ i < q, ∃ o : Bool, ∀ z : Switch, z 1 = o → z (handle i) = false →
          e ∈ imageAt n z (F b))) := by
  refine ⟨panels q n,fun b => ⟨panel_valid h b,panel_hybrids h b⟩,
    fun _ _ hi w => key_bit h hi w _,?_,?_⟩
  · intro b c w f
    exact Subset.antisymm (hidden_le h f) (hidden_le h (fun i l t => (f i l t).symm))
  intro b e he
  obtain ⟨w,j⟩ := mem_imageSet.mp he
  exact press h p b w j

end QuartetBlobProof
