module

public import NMCBalls.Main
public import NMCBalls.EnumerationDefs

@[expose] public section

namespace NMCBalls

open GDLCount
open GDLCount.Tree

theorem mem_sphere (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (c : s.State) (k : ℕ) :
    a ∈ sphere s t b c k ↔
      Global s.allowed (fun c d => compatible c.val d.val) t a ∧
      root t a = c ∧ nmcDistance s t b a = k := by
  classical
  simp [sphere]

theorem mem_productions (s : SpeciesTree) (l r : GDLCount.Tree)
    (b : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ) (p : Choice s k) :
    p ∈ productions s l r b c k ↔
      s.allowed (.fork l r) c ∧
      compatible c.val p.leftCell.val ∧ compatible c.val p.rightCell.val ∧
      0 < (histogramAt s l b.2.1 p.leftCell).coeff p.leftCost ∧
      0 < (histogramAt s r b.2.2 p.rightCell).coeff p.rightCost ∧
      coordinateDistance s (.fork l r) b.1 c + p.leftCost + p.rightCost = k := by
  classical
  simp [productions]

theorem histogramAt_pos_of_mem (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (c : s.State) (k : ℕ)
    (ha : a ∈ sphere s t b c k) : 0 < (histogramAt s t b c).coeff k := by
  rw [histogramAt_coeff]
  exact Finset.card_pos.mpr ⟨a, ha⟩

theorem nmcDistance_fork (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) :
    nmcDistance s (.fork l r) b a =
      coordinateDistance s (.fork l r) b.1 a.1 +
      nmcDistance s l b.2.1 a.2.1 + nmcDistance s r b.2.2 a.2.2 := by
  simp [nmcDistance, Tree.cost]

theorem sphere_leaf (s : SpeciesTree) (x : Path) (b a c : s.State) (k : ℕ) :
    a ∈ sphere s (.leaf x) b c k ↔
      a = c ∧ s.allowed (.leaf x) c ∧ coordinateDistance s (.leaf x) b c = k := by
  rw [mem_sphere]
  change (s.allowed (.leaf x) a ∧ a = c ∧ coordinateDistance s (.leaf x) b a = k) ↔ _
  constructor
  · rintro ⟨ha, rfl, hk⟩
    exact ⟨rfl, ha, hk⟩
  · rintro ⟨rfl, ha, hk⟩
    exact ⟨ha, rfl, hk⟩

theorem production_sound (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ)
    (p : Choice s k) (hp : p ∈ productions s l r b c k)
    (ha : generates s l r b c k p a) :
    a ∈ sphere s (.fork l r) b c k := by
  classical
  rcases a with ⟨u, al, ar⟩
  rcases ha with ⟨hu, hal, har⟩
  change u = c at hu
  subst u
  have hp' := (mem_productions s l r b c k p).mp hp
  have hl := (mem_sphere s l b.2.1 al p.leftCell p.leftCost).mp hal
  have hr := (mem_sphere s r b.2.2 ar p.rightCell p.rightCost).mp har
  have hll := (global_iff_local (allowed := s.allowed)
    (rel := fun c d => compatible c.val d.val) (fun h1 h2 => compatible_trans h1 h2) l al).mp hl.1
  have hrl := (global_iff_local (allowed := s.allowed)
    (rel := fun c d => compatible c.val d.val) (fun h1 h2 => compatible_trans h1 h2) r ar).mp hr.1
  have hlocal : Local s.allowed (fun c d => compatible c.val d.val)
      (.fork l r) (c, al, ar) := by
    refine ⟨hp'.1, ?_, ?_, hll, hrl⟩
    · simpa only [hl.2.1] using hp'.2.1
    · simpa only [hr.2.1] using hp'.2.2.1
  apply (mem_sphere s (.fork l r) b (c, al, ar) c k).mpr
  refine ⟨(global_iff_local (allowed := s.allowed)
    (rel := fun c d => compatible c.val d.val)
    (fun h1 h2 => compatible_trans h1 h2) _ _).mpr hlocal, rfl, ?_⟩
  rw [nmcDistance_fork, hl.2.2, hr.2.2]
  exact hp'.2.2.2.2.2

theorem production_complete (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ)
    (ha : a ∈ sphere s (.fork l r) b c k) :
    ∃ p : Choice s k, p ∈ productions s l r b c k ∧ generates s l r b c k p a := by
  classical
  have h := (mem_sphere s (.fork l r) b a c k).mp ha
  have hlocal := (global_iff_local (allowed := s.allowed)
    (rel := fun c d => compatible c.val d.val)
    (fun h1 h2 => compatible_trans h1 h2) _ _).mp h.1
  have hroot : a.1 = c := h.2.1
  have hcost : coordinateDistance s (.fork l r) b.1 c +
      nmcDistance s l b.2.1 a.2.1 + nmcDistance s r b.2.2 a.2.2 = k := by
    simpa only [nmcDistance_fork, hroot] using h.2.2
  have hleft : nmcDistance s l b.2.1 a.2.1 < k + 1 := by omega
  have hright : nmcDistance s r b.2.2 a.2.2 < k + 1 := by omega
  let p : Choice s k := (root l a.2.1, root r a.2.2,
    ⟨nmcDistance s l b.2.1 a.2.1, hleft⟩,
    ⟨nmcDistance s r b.2.2 a.2.2, hright⟩)
  have hal : a.2.1 ∈ sphere s l b.2.1 p.leftCell p.leftCost :=
    (mem_sphere _ _ _ _ _ _).mpr ⟨h.1.2.2.2.1, rfl, rfl⟩
  have har : a.2.2 ∈ sphere s r b.2.2 p.rightCell p.rightCost :=
    (mem_sphere _ _ _ _ _ _).mpr ⟨h.1.2.2.2.2, rfl, rfl⟩
  refine ⟨p, ?_, hroot, hal, har⟩
  apply (mem_productions _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, histogramAt_pos_of_mem _ _ _ _ _ _ hal,
    histogramAt_pos_of_mem _ _ _ _ _ _ har, hcost⟩
  · simpa only [hroot] using hlocal.1
  · simpa only [hroot] using hlocal.2.1
  · simpa only [hroot] using hlocal.2.2.1

theorem Choice.ext {s : SpeciesTree} {k : ℕ} {p q : Choice s k}
    (hl : p.leftCell = q.leftCell) (hr : p.rightCell = q.rightCell)
    (hkl : p.leftCost = q.leftCost) (hkr : p.rightCost = q.rightCost) : p = q := by
  exact Prod.ext hl (Prod.ext hr (Prod.ext (Fin.ext hkl) (Fin.ext hkr)))

theorem generates_unique (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ)
    {p q : Choice s k} (hp : generates s l r b c k p a)
    (hq : generates s l r b c k q a) : p = q := by
  have hpl := (mem_sphere _ _ _ _ _ _).mp hp.2.1
  have hpr := (mem_sphere _ _ _ _ _ _).mp hp.2.2
  have hql := (mem_sphere _ _ _ _ _ _).mp hq.2.1
  have hqr := (mem_sphere _ _ _ _ _ _).mp hq.2.2
  exact Choice.ext (hpl.2.1.symm.trans hql.2.1) (hpr.2.1.symm.trans hqr.2.1)
    (hpl.2.2.symm.trans hql.2.2) (hpr.2.2.symm.trans hqr.2.2)

/-- Every internal mapping has exactly one productive production. -/
theorem sphere_iff_unique_production (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ) :
    a ∈ sphere s (.fork l r) b c k ↔
      ∃! p : Choice s k,
        p ∈ productions s l r b c k ∧ generates s l r b c k p a := by
  constructor
  · intro ha
    obtain ⟨p, hp, hgen⟩ := production_complete s l r b a c k ha
    refine ⟨p, ⟨hp, hgen⟩, ?_⟩
    intro q hq
    exact generates_unique s l r b a c k hq.2 hgen
  · rintro ⟨p, hp, _⟩
    exact production_sound s l r b a c k p hp.1 hp.2

end NMCBalls
