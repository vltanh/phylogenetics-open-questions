module
public import BackboneDegree.Count
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem viable.allowed (h : viable C s) : Allowed C s := h.choose_spec.root

theorem viable.ne (h : viable C s) : s.Nonempty := by
  obtain ⟨t,ht⟩ := h
  rw [← ht.leaves]
  exact taxa_ne t

theorem viable.join (hu : viable C u) (hv : viable C v) (hd : Disjoint u v)
    (he : u ∪ v = s) (ha : Allowed C s) : viable C s := by
  rcases order_cases Fin.val_injective.injOn hu.ne hv.ne hd he with h|h
  · exact ⟨_,hu.choose_spec.join hv.choose_spec hd he h ha⟩
  exact ⟨_,hv.choose_spec.join hu.choose_spec hd.symm ((union_comm _ _).trans he) h ha⟩

theorem viable.split (h : viable C s) (hn : 1 < s.card) :
    ∃ u v, Disjoint u v ∧ u ∪ v = s ∧ viable C u ∧ viable C v := by
  obtain ⟨t,ht⟩ := h
  cases t with
  | tip a => rw [← ht.leaves,taxa_tip,card_singleton] at hn; omega
  | fork l b =>
    obtain ⟨hl,hb,hd,he,_⟩ := tree_fork.mp ht
    exact ⟨_,_,hd,he,⟨_,hl⟩,⟨_,hb⟩⟩

theorem aligns.refl (C : Fin k → Fin n → Fin r) (s : Finset (Fin n)) :
    aligns C s s := fun _ => Subset.refl _

theorem aligns.trans (h : aligns C s u) (h' : aligns C u v) :
    aligns C s v := fun j => Subset.trans (h' j) (h j)

theorem aligns.allowed (h : aligns C s u) (hs : Allowed C s) : Allowed C u :=
  fun j => (card_le_card (h j)).trans (hs j)

theorem aligns.union (hu : aligns C s u) (hv : aligns C s v) : aligns C s (u ∪ v) := by
  intro j a ha
  obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp ha
  simp only [mem_union,not_or] at hx hy
  rcases hx with h|h
  · exact hu j (mem_cross.mpr ⟨x,h,y,hy.1,e,f⟩)
  exact hv j (mem_cross.mpr ⟨x,h,y,hy.2,e,f⟩)

theorem aligns.diff (hu : aligns C s u) (hv : aligns C s v) : aligns C s (u \ v) := by
  intro j a ha
  obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp ha
  obtain ⟨xu,xv⟩ := mem_sdiff.mp hx
  by_cases t : y ∈ u
  · have yv : y ∈ v := by
      by_contra yv
      exact hy (mem_sdiff.mpr ⟨t,yv⟩)
    exact hv j (mem_cross.mpr ⟨y,yv,x,xv,f,e⟩)
  exact hu j (mem_cross.mpr ⟨x,xu,y,t,e,f⟩)

theorem shares {i : Fin r} (hd : Disjoint u v) (he : u ∪ v = s)
    (h : i ∈ crosses c u) : i ∈ crosses c s ∨ i ∈ crosses c v := by
  subst s
  obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp h
  by_cases a : y ∈ v
  · exact .inr (mem_cross.mpr ⟨y,a,x,disjoint_left.mp hd hx,f,e⟩)
  exact .inl (mem_cross.mpr ⟨x,mem_union_left _ hx,y,by simp [hy,a],e,f⟩)

theorem center (hd : Disjoint u v) (he : u ∪ v = s)
    (hs : Allowed C s) (hv : Allowed C v)
    (hn : ¬indexed C u) : aligns C u s ∧ aligns C u v := by
  have pair (j) : (crosses (C j) u).Nonempty :=
    ne_empty_iff_nonempty.mp fun eq => hn (.inr ⟨j,eq⟩)
  have a : aligns C u s := by
    intro j i hi
    obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp hi
    rw [← he,mem_union] at hx
    rw [← he,mem_union,not_or] at hy
    rcases hx with h|h
    · exact mem_cross.mpr ⟨x,h,y,hy.1,e,f⟩
    have hi' := (mem_cross (c := C j) (s := v) (a := i)).mpr ⟨x,h,y,hy.2,e,f⟩
    obtain ⟨b,hb⟩ := pair j
    rcases shares hd he hb with a|a
    · exact (card_le_one.mp (hs j) _ a _ hi) ▸ hb
    exact (card_le_one.mp (hv j) _ a _ hi') ▸ hb
  refine ⟨a,?_⟩
  intro j i hi
  rcases shares hd.symm ((union_comm _ _).trans he) hi with h|h
  · exact a j h
  exact h

end BackboneDegree
