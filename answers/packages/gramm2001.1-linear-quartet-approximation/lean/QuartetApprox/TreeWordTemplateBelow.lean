module
public import QuartetApprox.TreeWordTemplateIndex
public import QuartetApprox.TreeWordRouteBelow
@[expose] public section
namespace QuartetApprox.TreeWordTemplate
open TreeWordRouteStream (lowerEdges)

theorem anchor_faithful {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor) :
    FaithfulOn (Finset.range b) (anchorLabel anchor) := by
  intro i hib j hjb
  have hi' : i<b := Finset.mem_range.mp hib
  have hj' : j<b := Finset.mem_range.mp hjb
  constructor
  · intro he
    have h : anchor ⟨i,hi'⟩=anchor ⟨j,hj'⟩ := by simpa [anchorLabel,hi',hj'] using he
    exact congrArg (fun k : Fin b => k.val) (hi h)
  · rintro rfl; rfl

theorem image_mem_edges_iff (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (t : Tree Nat) (ht : clade t⊆G) (e : Finset Nat) (he : e⊆G) :
    e.image g∈edgeNames (rename g t) ↔ e∈edgeNames t := by
  rw [edgeNames_rename,List.mem_map]
  constructor
  · rintro ⟨q,hq,heq⟩
    have hqeq := (image_eq_iff G g faithful q e ((edgeName_subset t q hq).trans ht) he).mp heq
    exact hqeq ▸ hq
  · intro h
    exact ⟨e,h,rfl⟩

/-- The strict-descendant edge table is fixed by the finite template;
faithful runtime anchor labels change only its literal edge names. -/
theorem lowerEdges_rename (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (t : Tree Nat) (ht : clade t⊆G) (e : Finset Nat) (he : e⊆G) :
    lowerEdges (rename g t) (e.image g)=(lowerEdges t e).map (fun q => q.image g) := by
  induction t with
  | tip x => rfl
  | fork l r hl hr =>
    have htl : clade l⊆G := fun x hx => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inl hx)
    have htr : clade r⊆G := fun x hx => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inr hx)
    have hroot : e.image g=clade (.fork (rename g l) (rename g r)) ↔ e=clade (.fork l r) := by
      rw [← rename_fork,clade_rename]
      exact image_eq_iff G g faithful e _ he ht
    have hleft := image_mem_edges_iff G g faithful l htl e he
    by_cases root : e=clade (.fork l r)
    · subst e
      have root' : (clade (.fork l r)).image g=clade (.fork (rename g l) (rename g r)) := by
        rw [← rename_fork,clade_rename]
      simp only [rename_fork,lowerEdges,root',ite_true,
        edgeNames_rename,List.map_append]
    · have root' : e.image g≠clade (.fork (rename g l) (rename g r)) := fun h => root (hroot.mp h)
      by_cases left : e∈edgeNames l
      · have left' := hleft.mpr left
        simpa only [rename_fork,lowerEdges,root,root',left,left',ite_false,ite_true] using hl htl
      · have left' : e.image g∉edgeNames (rename g l) := fun h => left (hleft.mp h)
        simpa only [rename_fork,lowerEdges,root,root',left,left',ite_false] using hr htr

theorem mem_lowerEdges_subset (t : Tree Nat) (e q : Finset Nat) (hq : q∈lowerEdges t e) : q⊆clade t := by
  induction t with
  | tip x => simp [lowerEdges] at hq
  | fork l r hl hr =>
    simp only [lowerEdges] at hq
    split at hq
    · rcases List.mem_append.mp hq with h | h
      · exact (edgeName_subset l q h).trans (by intro x hx; simp only [clade_fork,Finset.mem_union]; exact Or.inl hx)
      · exact (edgeName_subset r q h).trans (by intro x hx; simp only [clade_fork,Finset.mem_union]; exact Or.inr hx)
    · split at hq
      · exact (hl hq).trans (by intro x hx; simp only [clade_fork,Finset.mem_union]; exact Or.inl hx)
      · exact (hr hq).trans (by intro x hx; simp only [clade_fork,Finset.mem_union]; exact Or.inr hx)

theorem image_mem_lowerEdges_iff (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (t : Tree Nat) (ht : clade t⊆G) (e q : Finset Nat) (he : e⊆G) (hq : q⊆G) :
    q.image g∈lowerEdges (rename g t) (e.image g) ↔ q∈lowerEdges t e := by
  rw [lowerEdges_rename G g faithful t ht e he,List.mem_map]
  constructor
  · rintro ⟨u,hu,huq⟩
    have heq := (image_eq_iff G g faithful u q ((mem_lowerEdges_subset t e u hu).trans ht) hq).mp huq
    exact heq ▸ hu
  · intro h; exact ⟨q,h,rfl⟩

end QuartetApprox.TreeWordTemplate
