module

public import TemporalRefinement.Detach

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}

namespace Fringe

variable (h : Fringe m G H X q p x D r)

include h


theorem order_lift (hh : Fits m H (X.erase x) p) :
    ∃ f : V → ℕ, ∀ e ∈ G.arcs, f e.1 < f e.2 := by
  obtain ⟨g,hg⟩ := hh.acyclic
  let n := H.vertices.sup g
  let f (v : V) := if v ∈ H.vertices then g v else if v = r then n+1 else n+2
  have hlow (v : V) (hv : v ∈ H.vertices) : f v ≤ n := by
    rw [show f v = g v from ite_eq_left hv]
    exact le_sup (f := g) hv
  have ht (w : V) (hw : w ∈ rim q D x r) : f w = if w = r then n+1 else n+2 :=
    ite_eq_right (disjoint_right.mp h.clear hw)
  refine ⟨f,?_⟩
  rintro ⟨v,w⟩ he
  change f v < f w
  rcases h.incident he with h0 | ⟨i,hi,rfl,hw⟩ | ⟨rfl,hn,rfl⟩
  · rw [show f v = _ from ite_eq_left (h.stem.ends h0).1,
      show f w = _ from ite_eq_left (h.stem.ends h0).2]
    exact hg _ h0
  · have hb := hlow _ (h.port hi)
    have hi' : w ∈ rim q D x r := by
      rcases hw with rfl | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))
      exact mem_insert_self _ _
    rw [ht w hi']
    split <;> omega
  · rw [ht _ (mem_insert_self _ _), ht _ (mem_insert_of_mem (mem_insert_self _ _)),
      ite_eq_left rfl, ite_eq_right hn.symm]
    omega

theorem clock_lift (hh : Fits m H (X.erase x) p) : temporal G := by
  obtain ⟨g,hg⟩ := hh.times
  let n := H.vertices.sup g
  let f (v : V) := if v ∈ D.image p ∨ (v = r ∧ r ≠ q x) then n+1
    else if v ∈ H.vertices then g v else n+2
  have old_time (v : V) (hv : v ∈ H.vertices) (hn : v ∉ D.image p) : f v = g v := by
    have he : ¬(v ∈ D.image p ∨ v = r ∧ r ≠ q x) := fun h0 => h0.elim hn (fun he =>
      (h.ne_old hv).1 he.1)
    simp only [f,ite_eq_right he,ite_eq_left hv]
  have same (i : ℕ) (hi : i ∈ D) : f (p i) = n+1 :=
    ite_eq_left (Or.inl (mem_image_of_mem _ hi))
  have end_time (v : V) (hv : v ∈ rim q D x r) (hne : v = r → r = q x) : f v = n+2 := by
    have hn := disjoint_right.mp h.clear hv
    have h1 : v ∉ D.image p := by
      intro hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      exact hn (h.port hi)
    have h2 : ¬(v ∈ D.image p ∨ v = r ∧ r ≠ q x) :=
      fun h0 => h0.elim h1 (fun h0 => h0.2 (hne h0.1))
    simp only [f,ite_eq_right h2,ite_eq_right hn]
  have hr (hn : r ≠ q x) : f r = n+1 := ite_eq_left (Or.inr ⟨rfl,hn⟩)
  have hq : f (q x) = n+2 :=
    end_time _ (mem_insert_of_mem (mem_insert_self _ _)) Eq.symm
  refine ⟨f,?_⟩
  rintro ⟨v,w⟩ he
  dsimp only
  rcases h.incident he with h0 | ⟨i,hi,rfl,hw⟩ | ⟨rfl,hn,rfl⟩
  · have hs := h.stem.ends h0
    have hn : v ∉ D.image p := by
      intro hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      exact hh.extinct (h.inside hi) h0
    rw [old_time _ hs.1 hn,h.old _ hs.2]
    by_cases hd : w ∈ D.image p
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have hl := hh.tip_low (h.inside hi)
      have hb : g v ≤ n := le_sup (f := g) hs.1
      rw [same i hi,ite_eq_right (by omega : ¬2 ≤ (pre H.arcs (p i)).card)]
      omega
    rw [old_time _ hs.2 hd]
    exact hg _ h0
  · rw [same i hi]
    rcases hw with rfl | rfl
    · rw [h.shoots i hi,card_singleton,
        end_time _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi)))
          (fun he => ((h.distinct hi).2 he).elim),ite_eq_right (by decide : ¬2 ≤ 1)]
      omega
    by_cases hn : w = q x
    · rw [hn,hq,h.low_x,ite_eq_right (by decide : ¬2 ≤ 1)]
      omega
    have hb := mt h.sign.mpr hn
    have hp := card_pos.mpr h.donors
    rw [hr hn,h.branch_count,ite_eq_left (by omega : 2 ≤ D.card)]
  · rw [hr hn,hq,h.low_x,ite_eq_right (by decide : ¬2 ≤ 1)]
    omega

theorem grow_child (hh : Fits m H (X.erase x) p) : treeChild G := by
  intro v hv hv'
  rcases h.part hv with ho | rfl | rfl | ⟨d,hd,rfl⟩
  · by_cases he : v ∈ D.image p
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact ⟨q i,by rw [h.exits hi]; exact mem_insert_self _ _,by rw [h.shoots i hi,card_singleton]⟩
    rw [h.same_exit ho he] at hv' ⊢
    obtain ⟨w,hw,hw1⟩ := hh.child v ho hv'
    exact ⟨w,hw,(congrArg Finset.card (h.old w (h.stem.ends (outgoing.mp hw)).2)).trans hw1⟩
  · by_cases hr : v = q x
    · exact (ne_empty_iff_nonempty.mpr hv' (hr.symm ▸ h.end_x)).elim
    rw [h.end_node hr]
    exact ⟨_,mem_singleton_self _,h.low_x⟩
  · exact (ne_empty_iff_nonempty.mpr hv' h.end_x).elim
  · exact (ne_empty_iff_nonempty.mpr hv' (h.end_d hd)).elim

theorem grow (hh : Fits m H (X.erase x) p) : Fits m G X q := by
  refine ⟨h.top,h.order_lift hh,h.grow_child hh,h.clock_lift hh,?_,h.leaf,?_,?_,?_⟩
  · intro i hi
    by_cases he : i = x
    · exact he.symm ▸ h.down
    have hc := mem_erase.mpr ⟨he,hi⟩
    by_cases hd : i ∈ D
    · exact h.shoot hd
    rw [h.rest _ hc hd]
    exact h.old_sub (h.slot _ hc)
  · intro v hv
    rcases h.part hv with ho | he | he | ⟨d,hd,rfl⟩
    · by_cases he : v ∈ D.image p
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        have hn := h.ne_old ho
        apply iff_of_false
        · intro hp
          obtain ⟨j,hj,hij⟩ := mem_image.mp hp
          have hjx : j ≠ x := fun he => hn.2.1 (hij.symm.trans (congrArg q he))
          have hd : j ∉ D := fun hd => hn.2.2 _ hd hij.symm
          have hj' := mem_erase.mpr ⟨hjx,hj⟩
          rw [h.rest j hj' hd] at hij
          exact hd ((h.tag hj' (h.inside hi) hij).symm ▸ hi)
        rw [h.exits hi]
        exact ne_empty_iff_nonempty.mpr (insert_nonempty _ _)
      rw [h.old_tip ho he,h.same_exit ho he]
      exact hh.tip _ ho
    · rw [he]
      by_cases hr : r = q x
      · rw [hr]
        exact iff_of_true (mem_image_of_mem _ h.live) h.end_x
      rw [h.end_node hr]
      exact iff_of_false (h.extra hr) (ne_empty_iff_nonempty.mpr (singleton_nonempty _))
    · rw [he]
      exact iff_of_true (mem_image_of_mem _ h.live) h.end_x
    exact iff_of_true (mem_image_of_mem _ (h.live_donor hd)) (h.end_d hd)
  · intro v hv hl hp
    rcases h.part hv with ho | he | he | ⟨i,hi,rfl⟩
    · by_cases he : v ∈ D.image p
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        rw [h.exits hi,card_insert_of_notMem (by simpa only [mem_singleton] using
          (h.distinct hi).2),card_singleton]
      rw [h.same_exit ho he] at hp ⊢
      exact hh.low _ ho ((h.old _ ho) ▸ hl) hp
    · rw [he,h.branch_count] at hl
      have hh := h.sign.mpr (le_antisymm hl (card_pos.mpr h.donors))
      rw [he,hh,h.end_x] at hp
      exact (not_nonempty_empty hp).elim
    · exact (ne_empty_iff_nonempty.mpr hp (he.symm ▸ h.end_x)).elim
    exact (ne_empty_iff_nonempty.mpr hp (h.end_d hi)).elim
  intro v hv hl
  rcases h.part hv with ho | he | he | ⟨i,hi,rfl⟩
  · have he : v ∉ D.image p := by
      intro hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      rw [h.old _ ho] at hl
      have := hh.tip_low (h.inside hi)
      omega
    rw [h.old _ ho] at hl ⊢
    rw [h.same_exit ho he]
    exact hh.high _ ho hl
  · rw [he,h.branch_count] at hl ⊢
    have hn : r ≠ q x := fun h0 => by have := h.sign.mp h0;omega
    rw [h.end_node hn,card_singleton]
    exact ⟨rfl,fun hb => le_antisymm (h.cap hb) hl⟩
  · rw [he,h.low_x] at hl
    omega
  rw [h.shoots i hi,card_singleton] at hl
  omega

end Fringe

end TemporalRefinement
