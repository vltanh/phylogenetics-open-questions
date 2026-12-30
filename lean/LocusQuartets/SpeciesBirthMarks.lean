module

public import LocusQuartets.SpeciesBirthClock

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Root (lineages)
open LocusQuartets.Frame (cross)
open Geometry.Topology (Displays)

variable {α : Type*} [DecidableEq α] {B : Full α}

namespace Site

/-- Reordering the marks preserves both the true split and the alternative
under comparison. -/
def Aligned (f g : Frame α) : Prop :=
  focus g = focus f ∧ ∀ T, (f.Shows T ↔ g.Shows T) ∧ ((cross f).Shows T ↔ (cross g).Shows T)

private def sides (f : Frame α) : Frame α :=
  ⟨f.z,f.w,f.x,f.y,f.zw,f.xy,f.xz.symm,f.yz.symm,f.xw.symm,f.yw.symm⟩

private def partners (f : Frame α) : Frame α :=
  ⟨f.y,f.x,f.w,f.z,f.xy.symm,f.zw.symm,f.yw,f.yz,f.xw,f.xz⟩

private theorem aligned_refl (f : Frame α) : Aligned f f :=
  ⟨rfl,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

private theorem aligned_sides (f : Frame α) : Aligned f (sides f) := by
  constructor
  · ext i
    simp [sides,focus]
    grind
  intro T
  exact ⟨⟨fun h => Displays.symm h,fun h => Displays.symm h⟩,
    ⟨fun h => Displays.swap_right (Displays.swap_left h),
      fun h => Displays.swap_right (Displays.swap_left h)⟩⟩

private theorem aligned_partners (f : Frame α) : Aligned f (partners f) := by
  constructor
  · ext i
    simp [partners,focus]
    grind
  intro T
  exact ⟨⟨fun h => Displays.swap_right (Displays.swap_left h),
      fun h => Displays.swap_right (Displays.swap_left h)⟩,
    ⟨fun h => Displays.symm h,fun h => Displays.symm h⟩⟩

theorem Aligned.trans {f g j : Frame α} (a : Aligned f g) (b : Aligned g j) :
    Aligned f j :=
  ⟨b.1.trans a.1, fun T => ⟨(a.2 T).1.trans (b.2 T).1,(a.2 T).2.trans (b.2 T).2⟩⟩

variable (s : Site B) {f : Frame α}

theorem valid : s.tree.Valid := s.below.valid B.valid

private theorem contains_pair (hf : f.Shows B.topology) (h : 2 ≤ s.tree.count (focus f)) :
    (f.x ∈ s.tree.tips ∧ f.y ∈ s.tree.tips) ∨ (f.z ∈ s.tree.tips ∧ f.w ∈ s.tree.tips) := by
  have hh : ∃ A, B.tree.PairOn (focus f) A ∧ A ⊆ s.tree.tips := by
    by_cases he : s.tree.count (focus f) = 2
    · obtain ⟨b,hb,hc⟩ := s.branch
      have e : s.tree.tips = b.1 := Finset.coe_injective hc
      exact ⟨s.tree.marks (focus f),⟨he,b,hb,by rw [← e]; rfl⟩,Finset.inter_subset_left⟩
    obtain ⟨b,hb,hm⟩ := Tree.pair_branch (M := focus f) s.valid (by omega)
    have ht : s.tree.PairOn (focus f) (b.1 ∩ focus f) := ⟨hm,b,hb,rfl⟩
    exact ⟨_,s.below.pair ht,ht.marked.trans Finset.inter_subset_left⟩
  obtain ⟨A,hA,hm⟩ := hh
  rcases true_side hf hA with rfl | rfl
  · exact .inl ⟨hm (by simp),hm (by simp)⟩
  · exact .inr ⟨hm (by simp),hm (by simp)⟩

structure Order (s : Site B) (f : Frame α) where
  frame : Frame α
  aligned : Aligned f frame
  rare : s.tree.count (focus f) ≤ 1 →
    frame.y ∉ s.tree.tips ∧ frame.z ∉ s.tree.tips ∧ frame.w ∉ s.tree.tips
  shared : 2 ≤ s.tree.count (focus f) → frame.x ∈ s.tree.tips ∧ frame.y ∈ s.tree.tips

private theorem rare_marks {g : Frame α} (h : Aligned f g)
    (hm : s.tree.count (focus f) ≤ 1) (hx : g.x ∈ s.tree.tips) :
    g.y ∉ s.tree.tips ∧ g.z ∉ s.tree.tips ∧ g.w ∉ s.tree.tips := by
  rw [← h.1,Tree.count,Tree.marks] at hm
  have h' : ∀ a ∈ focus g, a ∈ s.tree.tips → g.x = a := fun a ha h₁ =>
    Finset.card_le_one_iff.mp hm (Finset.mem_inter.mpr ⟨hx,by simp [focus]⟩)
      (Finset.mem_inter.mpr ⟨h₁,ha⟩)
  exact ⟨fun h => g.xy (h' _ (by simp [focus]) h),
    fun h => g.xz (h' _ (by simp [focus]) h),fun h => g.xw (h' _ (by simp [focus]) h)⟩

theorem ordered (hf : f.Shows B.topology) : Nonempty (Order s f) := by
  by_cases h : 2 ≤ s.tree.count (focus f)
  · rcases s.contains_pair hf h with h₁ | h₂
    · exact ⟨⟨f,aligned_refl f,fun q => by omega,fun _ => h₁⟩⟩
    · exact ⟨⟨sides f,aligned_sides f,fun q => by omega,fun _ => h₂⟩⟩
  by_cases hx : f.x ∈ s.tree.tips
  · exact ⟨⟨f,aligned_refl f,fun hm => s.rare_marks (aligned_refl f) hm hx,fun q => (h q).elim⟩⟩
  by_cases hy : f.y ∈ s.tree.tips
  · exact ⟨⟨partners f,aligned_partners f,
      fun hm => s.rare_marks (aligned_partners f) hm hy,fun q => (h q).elim⟩⟩
  by_cases hz : f.z ∈ s.tree.tips
  · exact ⟨⟨sides f,aligned_sides f,
      fun hm => s.rare_marks (aligned_sides f) hm hz,fun q => (h q).elim⟩⟩
  exact ⟨⟨partners (sides f),(aligned_sides f).trans (aligned_partners _),
    fun _ => ⟨hz,hy,hx⟩,fun q => (h q).elim⟩⟩

def order (hf : f.Shows B.topology) := Classical.choice (s.ordered hf)

theorem Order.pair {s : Site B} (o : Order s f) (h : s.tree.count (focus f) = 2) :
    o.frame.z ∉ s.tree.tips ∧ o.frame.w ∉ s.tree.tips := by
  obtain ⟨hx,hy⟩ := o.shared h.ge
  have ht : ({o.frame.x,o.frame.y} : Finset α) ⊆ s.tree.marks (focus f) := by
    rw [← o.aligned.1]
    simp [Tree.marks,focus,hx,hy]
  have he := Finset.eq_of_subset_of_card_le ht (by rw [Finset.card_pair o.frame.xy]; exact h.le)
  have ha (a : α) (ha : a ∈ focus o.frame) (h' : a ∈ s.tree.tips) :
      a = o.frame.x ∨ a = o.frame.y := by
    have hm : a ∈ s.tree.marks (focus f) :=
      Finset.mem_inter.mpr ⟨h',by rw [← o.aligned.1]; exact ha⟩
    simpa [← he] using hm
  exact ⟨fun h => (ha _ (by simp [focus]) h).elim o.frame.xz.symm o.frame.yz.symm,
    fun h => (ha _ (by simp [focus]) h).elim o.frame.xw.symm o.frame.yw.symm⟩

end Site

namespace Mother

variable [Finite α]

def extra (α : Type*) [Finite α] : α ↪ ℕ := by
  letI := Fintype.ofFinite α
  exact (Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding

/-- Slots zero through three are the focal mothers. Slot four is reserved
for a completed daughter. All remaining mothers keep distinct names. -/
def name (f : Frame α) (a : α) :=
  if a = f.x then 0 else if a = f.y then 1 else if a = f.z then 2 else if a = f.w then 3
  else 5 + extra α a

variable (f : Frame α)

theorem name_x : name f f.x = 0 := by simp [name]
theorem name_y : name f f.y = 1 := by simp [name,f.xy.symm]
theorem name_z : name f f.z = 2 := by simp [name,f.xz.symm,f.yz.symm]
theorem name_w : name f f.w = 3 := by simp [name,f.xw.symm,f.yw.symm,f.zw.symm]

theorem injective : Function.Injective (name f) := by
  intro i j h
  have he := (extra α).injective
  unfold name at h
  split_ifs at h <;> first | contradiction | omega | grind

def mask (S : Finset α) := lineages.symm (S.image (name f))

theorem labels (S : Finset α) : lineages (mask f S) = S.image (name f) :=
  lineages.apply_symm_apply _

theorem at_name (S : Finset α) (x : α) : name f x ∈ lineages (mask f S) ↔ x ∈ S := by
  rw [labels,Finset.mem_image]
  simp [(injective f).eq_iff]

theorem zero (S : Finset α) : 0 ∈ lineages (mask f S) ↔ f.x ∈ S := by
  simpa only [name_x] using at_name f S f.x
theorem one (S : Finset α) : 1 ∈ lineages (mask f S) ↔ f.y ∈ S := by
  simpa only [name_y] using at_name f S f.y
theorem two (S : Finset α) : 2 ∈ lineages (mask f S) ↔ f.z ∈ S := by
  simpa only [name_z] using at_name f S f.z
theorem three (S : Finset α) : 3 ∈ lineages (mask f S) ↔ f.w ∈ S := by
  simpa only [name_w] using at_name f S f.w

theorem four (S : Finset α) : 4 ∉ lineages (mask f S) := by
  rw [labels]
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  unfold name at hi
  split_ifs at hi <;> omega

theorem focus_mask : (focus f).image (name f) = lineages 15 := by
  simp [focus,name_x,name_y,name_z,name_w,show lineages 15 = {0,1,2,3} by decide +kernel]

theorem all_four {S : Finset α} (h : focus f ⊆ S) : mask f S &&& 15 = 15 := by
  apply lineages.injective
  rw [Root.lineages_inter,labels,← focus_mask f]
  exact Finset.inter_eq_right.mpr (Finset.image_subset_image h)

def input (B : Full α) := mask f B.tree.tips ||| 16

theorem contains (B : Full α) : lineages 31 ⊆ lineages (input f B) := by
  have hs : lineages 15 ⊆ lineages (mask f B.tree.tips) := by
    rw [labels,← focus_mask f]
    exact Finset.image_subset_image (fun a _ => B.covers a)
  rw [input,Root.lineages_union,show lineages 31 = lineages 15 ∪ lineages 16 by decide +kernel]
  exact Finset.union_subset_union hs (Finset.Subset.refl _)

theorem input_size (B : Full α) : Root.size (input f B) = B.tree.tips.card + 1 := by
  rw [← Root.lineages_card,input,Root.lineages_union,show lineages 16 = {4} by decide +kernel,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (four f _)),labels,
    Finset.card_image_of_injective _ (injective f),Finset.card_singleton]

theorem focal_count (S : Finset α) :
    (lineages (mask f S) ∩ lineages 15).card = (S ∩ focus f).card := by
  rw [labels,← focus_mask f,← Finset.image_inter _ _ (injective f),
    Finset.card_image_of_injective _ (injective f)]

end Mother
end LocusQuartets.Species
