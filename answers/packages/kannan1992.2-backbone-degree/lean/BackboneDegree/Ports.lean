module
public import BackboneDegree.Base
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


abbrev spread (D : Finset (Finset (Fin n))) := D.biUnion id

structure Parts (D : Finset (Finset (Fin n))) : Prop where
  ne : ∀ s ∈ D, s.Nonempty
  separate : ∀ s ∈ D, ∀ u ∈ D, s ≠ u → Disjoint s u

theorem Parts.sub (h : Parts D) (hs : E ⊆ D) : Parts E :=
  ⟨fun s a => h.ne s (hs a),fun s a u b => h.separate s (hs a) u (hs b)⟩

theorem child_sub (h : s ∈ children H u) : s ∈ H ∧ s ⊂ u :=
  ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem below {w : Finset (Fin n)} (hs : s ∈ H) (hl : s ⊂ w) :
    ∃ a ∈ children H w, s ⊆ a := by
  let D := H.filter fun a => s ⊆ a ∧ a ⊂ w
  have hm : s ∈ D := mem_filter.mpr ⟨hs,Subset.refl _,hl⟩
  obtain ⟨a,ha,ma⟩ := exists_max_image D card ⟨_,hm⟩
  obtain ⟨hh,sa,aw⟩ := mem_filter.mp ha
  refine ⟨a,mem_filter.mpr ⟨hh,aw,?_⟩,sa⟩
  rintro ⟨b,hb,ab,bw⟩
  have he : b ∈ D := mem_filter.mpr ⟨hb,Subset.trans sa (ssubset_def.mp ab).1,bw⟩
  exact Nat.not_le.mpr (card_lt_card ab) (ma b he)

theorem child_parts (hn : 3 ≤ n) (hl : Laminar (backbone C o)) (s : Finset (Fin n)) :
    Parts (children (backbone C o) s) := by
  refine ⟨fun _ ha => base_ne hn (child_sub ha).1,?_⟩
  intro a ha b hb ne
  obtain ⟨aa,as'⟩ := child_sub ha
  obtain ⟨bb,bs⟩ := child_sub hb
  rcases hl a aa b bb with ab|ba|dis
  · exact ((mem_filter.mp ha).2.2 ⟨b,bb,Finset.ssubset_iff_subset_ne.mpr ⟨ab,ne⟩,bs⟩).elim
  · exact ((mem_filter.mp hb).2.2
      ⟨a,aa,Finset.ssubset_iff_subset_ne.mpr ⟨ba,Ne.symm ne⟩,as'⟩).elim
  exact dis

theorem child_union (hs : s ∈ backbone C o) (hb : 1 < s.card) :
    spread (children (backbone C o) s) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact (ssubset_def.mp (child_sub ha).2).1 xa
  intro hx
  have lt : ({x} : Finset _) ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,fun e => by rw [← e,card_singleton] at hb; omega⟩
  obtain ⟨a,ha,xa⟩ := below (taxon_mem hx hs) lt
  exact mem_biUnion.mpr ⟨a,ha,singleton_subset_iff.mp xa⟩

theorem in_spread {x : Fin n} (hs : s ∈ D) (hx : x ∈ s) : x ∈ spread D :=
  mem_biUnion.mpr ⟨s,hs,hx⟩

theorem spread_sub (he : E ⊆ D) : spread E ⊆ spread D := by
  intro x hx
  obtain ⟨s,hs,xs⟩ := mem_biUnion.mp hx
  exact in_spread (he hs) xs

theorem Parts.across (h : Parts D) (hs : s ∈ D) (he : E ⊆ D) (hn : s ∉ E) :
    Disjoint s (spread E) := by
  apply disjoint_left.mpr
  intro x hx h'
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp h'
  exact disjoint_left.mp (h.separate _ hs _ (he ha) (fun e => hn (e.symm ▸ ha))) hx xa

theorem Parts.contains (h : Parts D) {x : Fin n} (hs : s ∈ D) (hx : x ∈ s) (he : E ⊆ D) :
    x ∈ spread E ↔ s ∈ E :=
  ⟨fun hz => Classical.byContradiction fun hn => disjoint_left.mp (h.across hs he hn) hx hz,
    fun hm => in_spread hm hx⟩

theorem Parts.distinct (h : Parts D) {F : Finset (Finset (Fin n))}
    (he : E ⊆ D) (hf : F ⊆ D) (eq : spread E = spread F) : E = F := by
  ext a
  by_cases ha : a ∈ D
  · obtain ⟨x,hx⟩ := h.ne a ha
    rw [← h.contains ha hx he,eq,h.contains ha hx hf]
  exact iff_of_false (mt (@he a) ha) (mt (@hf a) ha)

theorem Parts.diff (h : Parts D) (he : E ⊆ D) :
    spread (D \ E) = spread D \ spread E := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,xs⟩ := mem_biUnion.mp hx
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hs
    exact mem_sdiff.mpr ⟨in_spread hd xs,disjoint_left.mp (h.across hd he hn) xs⟩
  intro hx
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hx
  obtain ⟨s,hs,xs⟩ := mem_biUnion.mp hd
  exact in_spread (mem_sdiff.mpr ⟨hs,fun a => hn (in_spread a xs)⟩) xs

theorem spread_nested (hl : Laminar H) (hs : s ∈ H)
    (he : E ⊆ children H s) (hu : u ∈ H) : nested u (spread E) := by
  have sub : spread E ⊆ s := by
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact (ssubset_def.mp (child_sub (he ha)).2).1 xa
  by_cases h : Disjoint u (spread E)
  · exact .inr (.inr h)
  obtain ⟨x,xu,xe⟩ := not_disjoint_iff.mp h
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp xe
  rcases hl u hu s hs with us|su|dis
  · by_cases heq : u = s
    · exact .inr (.inl (heq.symm ▸ sub))
    rcases hl u hu a (child_sub (he ha)).1 with ua|au|dis
    · exact .inl (fun _ hx => in_spread ha (ua hx))
    · by_cases eq : a = u
      · subst a; exact .inl (fun _ hx => in_spread ha hx)
      exact ((mem_filter.mp (he ha)).2.2 ⟨u,hu,Finset.ssubset_iff_subset_ne.mpr ⟨au,eq⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨us,heq⟩⟩).elim
    exact (disjoint_left.mp dis xu xa).elim
  · exact .inr (.inl (Subset.trans sub su))
  exact (disjoint_left.mp dis xu (sub xe)).elim

end BackboneDegree
