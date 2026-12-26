module
public import BackboneDegree.Centre
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem aligns.restrict (h : aligns C s u) (hv : v ⊆ s) :
    aligns C v (v ∩ u) := by
  intro j a ha
  obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp ha
  obtain ⟨xv,xu⟩ := mem_inter.mp hx
  by_cases h' : y ∈ v
  · have yu : y ∉ u := fun hy' => hy (mem_inter.mpr ⟨h',hy'⟩)
    obtain ⟨_,_,z,hz,_,ez⟩ := mem_cross.mp (h j (mem_cross.mpr ⟨x,xu,y,yu,e,f⟩))
    exact mem_cross.mpr ⟨x,xv,z,fun z' => hz (hv z'),e,ez⟩
  exact mem_cross.mpr ⟨x,xv,y,h',e,f⟩

theorem prune (h : aligns C s u) (hv : v ⊆ s) (ht : treeOK Fin.val v (Allowed C) t)
    (hne : (v ∩ u).Nonempty) : viable C (v ∩ u) := by
  induction t generalizing v with
  | tip a =>
    rw [← ht.leaves,taxa_tip] at hne
    have ha : a ∈ u := by
      obtain ⟨x,hx⟩ := hne
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact (mem_singleton.mp h1) ▸ h2
    have eq : v ∩ u = v := by rw [← ht.leaves,taxa_tip]; simp [ha]
    exact eq.symm ▸ (show viable C v from ⟨_,ht⟩)
  | fork l b il ib =>
    have hp := (h.restrict hv).allowed ht.root
    obtain ⟨hl,hb,hd,he,_⟩ := tree_fork.mp ht
    subst v
    have h1 := il (Subset.trans subset_union_left hv) hl
    have h2 := ib (Subset.trans subset_union_right hv) hb
    rw [union_inter_distrib_right] at hne hp ⊢
    by_cases a : (taxa l ∩ u).Nonempty
    · by_cases a' : (taxa b ∩ u).Nonempty
      · exact (h1 a).join (h2 a') (Disjoint.mono inter_subset_left inter_subset_left hd) rfl hp
      rw [not_nonempty_iff_eq_empty.mp a',union_empty]
      exact h1 a
    rw [not_nonempty_iff_eq_empty.mp a,empty_union] at hne ⊢
    exact h2 hne

theorem viable.restrict (h : viable C s) (hs : u ⊆ s) (hn : u.Nonempty) (ha : aligns C s u) :
    viable C u := by
  have he := inter_eq_right.mpr hs
  simpa only [he] using prune ha (Subset.refl _) h.choose_spec (by rw [he]; exact hn)

theorem pick_component (ha : aligns C s u) (hs : u ⊆ s) (hn : u.Nonempty) :
    ∃ v ⊆ u, component C s v := by
  let B := u.powerset.filter fun v => v.Nonempty ∧ aligns C s v
  have hu : u ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn,ha⟩
  obtain ⟨v,hv,hm⟩ := exists_min_image B card ⟨u,hu⟩
  obtain ⟨hv,hn',ha'⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp hv
  refine ⟨v,sub,Subset.trans sub hs,hn',ha',?_⟩
  intro w hw hne he
  exact Nat.not_le.mpr (card_lt_card hw) (hm w (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (ssubset_def.mp hw).1 sub),hne,he⟩))

theorem component_good (hv : viable C s) (hc : component C s u) :
    indexed C u ∧ viable C u := by
  obtain ⟨hs,hn,ha,hm⟩ := hc
  have hu := hv.restrict hs hn ha
  refine ⟨?_,hu⟩
  by_contra h
  have lt : 1 < u.card := by
    have ne : u.card ≠ 1 := fun he => h (.inl he)
    have := card_pos.mpr hn
    omega
  obtain ⟨a,b,hd,he,h1,h2⟩ := hu.split lt
  have sub := smaller_left h1.ne hd he
  have key : aligns C u b := by
    intro j i hi
    by_contra hn'
    obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp
      (show crosses (C j) u ≠ ∅ from fun e => h (.inr ⟨j,e⟩))
    have ax : i ∈ crosses (C j) a :=
      (shares hd.symm ((union_comm _ _).trans he) hi).resolve_left hn'
    obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp hz
    rw [← he,mem_union] at hx
    rw [← he,mem_union,not_or] at hy
    rcases hx with hx|hx
    · exact hn' ((card_le_one.mp (h1.allowed j) z
        (mem_cross.mpr ⟨x,hx,y,hy.1,e,f⟩) i ax) ▸ hz)
    exact hn' ((card_le_one.mp (h2.allowed j) z
      (mem_cross.mpr ⟨x,hx,y,hy.2,e,f⟩) i hi) ▸ hz)
  exact hm b sub h2.ne (ha.trans key)

end BackboneDegree
