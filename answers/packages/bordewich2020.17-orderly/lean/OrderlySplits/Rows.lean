module
public import OrderlySplits.Rooted
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {X Q : Finset α}

theorem Row.same (s : Row F X Q S) (t : Row F X Q T) (u : α) :
    u ∈ Q ∨ (u ∈ S ↔ u ∈ T) := by
  by_cases i : u ∈ Q
  · exact Or.inl i
  exact Or.inr ⟨fun j => t.2.1 (mem_sdiff.mpr ⟨s.1 j,i⟩),
    fun j => s.2.1 (mem_sdiff.mpr ⟨t.1 j,i⟩)⟩

theorem Row.identity (s : Row F X Q S) (t : Row F X Q T) :
    cut S + cut T + cut ((S ∩ T) ∩ Q) + cut ((S ∪ T) ∩ Q) =
    cut (S ∩ T) + cut (S ∪ T) + cut (S ∩ Q) + cut (T ∩ Q) := by
  funext a b
  have := s.same t a
  have := s.same t b
  simp only [Pi.add_apply,cut,mem_inter,mem_union]
  grind

theorem Block.nested (b : Block F X Q) (h : cornerClosed F) (i : independent F)
    (s : Row F X Q S) (t : Row F X Q T) : S ⊆ T ∨ T ⊆ S := by
  by_contra! k
  have m := s.2.2.resolve_right (fun e => k.1 (e ▸ t.2.1))
  have n := t.2.2.resolve_right (fun e => k.2 (e ▸ s.2.1))
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (ssubset_def.mp b.inside).2
  have a := s.2.1 hx
  have g := t.2.1 hx
  obtain ⟨d,_,e⟩ := h.combine m n ⟨x,mem_inter.mpr ⟨a,g⟩⟩ k.1 k.2 s.1 t.1 b.proper
  obtain ⟨L,l,r⟩ := i.coord m
  obtain ⟨z,_,hz⟩ := not_subset.mp (show ¬univ ⊆ X from fun v =>
    b.proper (Subset.antisymm (subset_univ _) v))
  have w : z ∉ S := mt (@s.1 z) hz
  have u : z ∉ T := mt (@t.1 z) hz
  have f : z ∉ Q := mt (@(ssubset_def.mp b.inside).1 z) hz
  have vanish {V : Finset α} (v : hasSide F V) (j : V ⊆ X) (p : X \ Q ⊆ V) :
      L (cut (V ∩ Q)) = 0 := by
    rcases b.proj h v j p with y|y
    · exact r y (sep_cut x z (by simp [a,w,(mem_sdiff.mp hx).2,f]))
    rw [y,cut_empty,map_zero]
  have dt : L (cut T) = 0 := by
    apply r n
    rw [ne_eq,cut_eq_iff]
    rintro (c|c)
    · exact k.1 c.subset
    have nw := w
    rw [c] at nw
    exact nw (mem_compl.mpr u)
  have di : L (cut (S ∩ T)) = 0 := by
    apply r d
    rw [ne_eq,cut_eq_iff]
    rintro (c|c)
    · exact k.1 (c.subset.trans inter_subset_right)
    have nw := w
    rw [c] at nw
    exact nw (mem_compl.mpr (by simp [w]))
  have du : L (cut (S ∪ T)) = 0 := by
    apply r e
    rw [ne_eq,cut_eq_iff]
    rintro (c|c)
    · exact k.2 (subset_union_right.trans c.symm.subset)
    have nw := w
    rw [c] at nw
    exact nw (mem_compl.mpr (by simp [w,u]))
  have q := congrArg L (s.identity t)
  simp only [map_add,l,dt,di,du,vanish m s.1 s.2.1,vanish n t.1 t.2.1,
    vanish d (inter_subset_left.trans s.1) (subset_inter s.2.1 t.2.1),
    vanish e (union_subset s.1 t.1) (s.2.1.trans subset_union_left)] at q
  norm_num at q

end OrderlySplits
