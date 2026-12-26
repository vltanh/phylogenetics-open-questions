module
public import TernaryTree.Defs
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem spans (a b p s : Block) (la : Lam a p) (lb : Lam b p)
    (dis : a ∩ b = ∅) (h : Straddles s a b) (sub : s ⊆ p) : a ∪ b ⊆ p := by
  simp only [Lam,Straddles,Touch,subset_iff,Finset.ext_iff,mem_union,mem_inter,
    notMem_empty] at *
  grind

theorem exclude (t f : Family) (s a b u : Block) (ht : Tree t)
    (g : Group t f s a b) (ns : s ∉ t) (h : Straddles u a b)
    (small : u ⊂ s) : u ∉ t ∧ ¬Gap t f u := by
  obtain ⟨at',bt,dis,e,_⟩ := g
  constructor
  · intro ut
    exact small.2 (e.symm ▸ spans a b u u (ht a at' u ut) (ht b bt u ut)
      dis h Subset.rfl : s ⊆ u)
  rintro ⟨p,pt,q,qt,_,eq,_⟩
  have sub : u ⊆ p := eq.symm ▸ sdiff_subset
  have big : s ⊆ p := by
    rw [e]
    exact spans a b p u (ht a at' p pt) (ht b bt p pt) dis h sub
  have la := ht a at' q qt
  have lb := ht b bt q qt
  have z := small.1
  have ne := small.2
  have ps : p ⊆ s := by
    simp only [Lam,Touch,Straddles,subset_iff,Finset.ext_iff,mem_union,mem_sdiff,mem_inter,
      notMem_empty] at la lb z ne eq h e big dis ⊢
    grind
  exact ns (Subset.antisymm ps big ▸ pt)

theorem descend (t f : Family) (s a b u p q w : Block) (ht : Tree t)
    (g : Group t f s a b) (h : Straddles u a b) (small : u ⊂ s)
    (pair : Group t f u p q) (child : Straddles w p q) : Straddles w a b := by
  obtain ⟨at',bt,dis,e,_⟩ := g
  obtain ⟨pt,qt,_,eq,_⟩ := pair
  have np : ¬Straddles p a b :=
    fun he => small.2 (by rw [e,eq]; exact (spans a b p p (ht a at' p pt)
      (ht b bt p pt) dis he Subset.rfl).trans subset_union_left)
  have nq : ¬Straddles q a b :=
    fun he => small.2 (by rw [e,eq]; exact (spans a b q q (ht a at' q qt)
      (ht b bt q qt) dis he Subset.rfl).trans subset_union_right)
  have sub := small.1
  simp only [Straddles,Touch,subset_iff,Finset.ext_iff,mem_union,mem_inter,notMem_empty]
    at np nq h child sub eq e dis ⊢
  grind

theorem witness (t f bad : Family) (s a b : Block) (ht : Tree t)
    (red : Reduced t f bad) (g : Group t f s a b) (ns : s ∉ t)
    (start : ∃ w ∈ f, w ⊂ s ∧ Straddles w a b) :
    ∃ w ∈ bad, w ∈ f ∧ w ⊂ s ∧ Straddles w a b := by
  classical
  let pool := f.filter fun w => w ⊂ s ∧ Straddles w a b
  obtain ⟨w,hw,v⟩ := start
  obtain ⟨u,hu,low⟩ := exists_min_image pool card ⟨w,mem_filter.mpr ⟨hw,v⟩⟩
  obtain ⟨uf,small,h⟩ := mem_filter.mp hu
  obtain ⟨nt,ng⟩ := exclude t f s a b u ht g ns h small
  rcases red u uf with exc|yes|gap|⟨p,q,pair,z,zf,zu,touch⟩
  · exact ⟨u,exc,uf,small,h⟩
  · exact False.elim (nt yes)
  · exact False.elim (ng gap)
  have zh := descend t f s a b u p q z ht g h small pair touch
  exact False.elim ((not_lt_of_ge (low z (mem_filter.mpr
    ⟨zf,ssubset_trans zu small,zh⟩))) (card_lt_card zu))

end TernaryTree
