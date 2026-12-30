module

public import Bicomb.ShapeLift

@[expose] public noncomputable section

namespace Bicomb.Lift

open scoped Classical

variable {x a b a' b' : Labels} {t u t' u' : Hierarchy}

def Relabel (a : Labels) (t : Hierarchy) (b : Labels) (u : Hierarchy) : Prop :=
  ∃ σ : Equiv.Perm ℕ, a.image σ = b ∧ t.image (Finset.image σ) = u

theorem Relabel.join (ha : Binary a t) (hb : Binary b u) (hd : Disjoint a b)
    (hd' : Disjoint a' b') (h₁ : Relabel a t a' t') (h₂ : Relabel b u b' u') :
    Relabel (a ∪ b) (fork a b t u) (a' ∪ b') (fork a' b' t' u') := by
  obtain ⟨σ,hσ,he⟩ := h₁
  obtain ⟨τ,hτ,hf⟩ := h₂
  let A : ↥a → ℕ := Subtype.val
  let B : ↥b → ℕ := Subtype.val
  have hi : Function.Injective A := Subtype.val_injective
  have hj : Function.Injective B := Subtype.val_injective
  have hin : Function.Injective (Sum.elim A B) :=
    hi.sumElim hj fun i j => Finset.disjoint_iff_ne.mp hd _ i.property _ j.property
  have hout : Function.Injective (Sum.elim (σ ∘ A) (τ ∘ B)) := by
    apply (σ.injective.comp hi).sumElim (τ.injective.comp hj)
    intro i j
    exact Finset.disjoint_iff_ne.mp hd' _ (hσ ▸ Finset.mem_image_of_mem σ i.property) _
      (hτ ▸ Finset.mem_image_of_mem τ j.property)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hin hout
  have left (i : ℕ) (hi : i ∈ a) : π i = σ i := hπ (Sum.inl ⟨i,hi⟩)
  have right (i : ℕ) (hi : i ∈ b) : π i = τ i := hπ (Sum.inr ⟨i,hi⟩)
  have hl : t.image (Finset.image π) = t' :=
    (Finset.image_congr (g := Finset.image σ) (fun d h => Finset.image_congr
      fun i hi => left i (Growth.below ha h hi))).trans he
  have hr : u.image (Finset.image π) = u' :=
    (Finset.image_congr (g := Finset.image τ) (fun d h => Finset.image_congr
      fun i hi => right i (Growth.below hb h hi))).trans hf
  have eq : (a ∪ b).image π = a' ∪ b' := by
    rw [Finset.image_union,Finset.image_congr left,Finset.image_congr right,hσ,hτ]
  exact ⟨π,eq,by rw [fork,Finset.image_insert,eq,Finset.image_union,hl,hr,fork]⟩

namespace Form

theorem nonneg (f : Form) (x : Labels) (t : Hierarchy) : 0 ≤ f.count x t := by
  by_cases h : Binary x t
  · induction f generalizing x t with
    | leaf => unfold count; split <;> norm_num
    | node l r hl hr =>
      cases h with
      | leaf i => rw [count,branch_tip]
      | node ha hb hd =>
        rw [count_node _ _ ha hb hd]
        exact add_nonneg (mul_nonneg (hl _ _ ha) (hr _ _ hb)) (mul_nonneg (hl _ _ hb) (hr _ _ ha))
  rw [count_zero _ h]

theorem represents (ht : Binary x t) :
    ∃ f : Form, f.size = x.card ∧ 0 < f.count x t ∧
      ∀ {y u}, Binary y u → f.count y u ≠ 0 → Relabel x t y u := by
  induction ht with
  | leaf i =>
    refine ⟨leaf,rfl,by simp [count,Binary.leaf],?_⟩
    intro y u h hu
    cases h with
    | leaf j => exact ⟨Equiv.swap i j,by simp,by simp⟩
    | node ha hb hd =>
      have he := root_card ha hb hd
      exact (hu (count_size leaf (by rw [size,he];omega) _)).elim
  | @node a b t u ha hb hd hl hr =>
    obtain ⟨l,lh,lp,le⟩ := hl
    obtain ⟨r,rh,rp,re⟩ := hr
    refine ⟨node l r,by rw [size,lh,rh,Finset.card_union_of_disjoint hd],?_,?_⟩
    · rw [count_node _ _ ha hb hd]
      exact add_pos_of_pos_of_nonneg (mul_pos lp rp)
        (mul_nonneg (l.nonneg _ _) (r.nonneg _ _))
    intro y v h hv
    cases h with
    | leaf i => exact (hv (by rw [count,branch_tip])).elim
    | @node a' b' t' u' ha' hb' hd' =>
      rw [count_node l r ha' hb' hd'] at hv
      by_cases he : l.count a' t' * r.count b' u' = 0
      · rw [he,zero_add] at hv
        have g := Relabel.join ha hb hd hd'.symm (le hb' (left_ne_zero_of_mul hv))
          (re ha' (right_ne_zero_of_mul hv))
        rwa [Finset.union_comm b' a',Shape.fork_comm b' a'] at g
      exact Relabel.join ha hb hd hd' (le ha' (left_ne_zero_of_mul he))
        (re hb' (right_ne_zero_of_mul he))

end Form

theorem fit_on {r : Law} (he : Exchangeable r) (x : Labels) (s : Finset Hierarchy)
    (hs : ∀ t ∈ s, Binary x t) :
    ∃ p : Law, Tilt p ∧ ∀ t ∈ s, p x t = r x t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,zero_tilt,by simp⟩
  | @insert t s _ ih =>
    have ht := hs t (Finset.mem_insert_self _ _)
    obtain ⟨p,hp,eq⟩ := ih fun u hu => hs u (Finset.mem_insert_of_mem hu)
    by_cases et : p x t = r x t
    · refine ⟨p,hp,fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact et
      exact eq v hv
    obtain ⟨f,ef,hf,hrep⟩ := Form.represents ht
    obtain ⟨q,hq,_,hqf⟩ := f.exists_tilt
    have nz : q x t ≠ 0 := by rw [hqf ht ef.symm]; exact hf.ne'
    refine ⟨_,hp.linear hq 1 ((r x t - p x t) / q x t),fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [one_mul,div_mul_cancel₀ _ nz]; ring
    have hn : q x u = 0 := by
      have hb := hs u (Finset.mem_insert_of_mem hu)
      rw [hqf hb ef.symm]
      by_contra hn
      obtain ⟨σ,hx,hv⟩ := hrep hb hn
      have e₁ := hp.exch x (Shape.tips ht) t σ
      have e₂ := he x (Shape.tips ht) t σ
      rw [hx,hv,eq u hu] at e₁
      rw [hx,hv] at e₂
      exact et (e₁.symm.trans e₂)
    rw [one_mul,hn,mul_zero,add_zero,eq u hu]

/-- Extend an arbitrary exchangeable signed mass at one level to a uniformly
Yule-dominated signed family. -/
theorem fit {r : Law} (he : Exchangeable r) (n : ℕ)
    (hz : ∀ x : Labels, x.card = n → ∀ t, ¬ Binary x t → r x t = 0) :
    ∃ p : Law, Tilt p ∧ ∀ x : Labels, x.card = n → ∀ t, p x t = r x t := by
  let s := Finset.range n
  obtain ⟨p,hp,h⟩ := fit_on he s (trees s) fun _ h => mem_trees.mp h
  refine ⟨p,hp,fun x hx t => ?_⟩
  by_cases hb : Binary x t
  · obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq x s (by simpa [s] using hx)
    rw [Finset.map_eq_image] at hσ
    change x.image σ = s at hσ
    rw [← hp.exch x (Shape.tips hb) t σ,← he x (Shape.tips hb) t σ,hσ]
    exact h _ (mem_trees.mpr (hσ ▸ binary_image hb σ))
  rw [hp.vanishes _ _ hb,hz _ hx _ hb]

end Bicomb.Lift
