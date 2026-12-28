module
public import RFOrder.Boundary
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem lastStep {V L : Type} (G : Net V L) (x y : V) (p : reach G x y) (ne : x ≠ y) :
    ∃ u, reach G x u ∧ G.arc u y := by
  cases p with
  | refl => exact False.elim (ne rfl)
  | tail h a => exact ⟨_,h,a⟩

theorem witness {V L : Type} [Fintype V] (G : Net V L) (tc : treeChild G) (x : V) :
    ∃ i, reach G x (G.tip i) ∧ ∀ y, reach G y (G.tip i) → reach G x y ∨ reach G y x := by
  have go : ∀ n z, size G z < n →
      ∃ i, reach G z (G.tip i) ∧ ∀ y, reach G y (G.tip i) → reach G z y ∨ reach G y z := by
    intro n
    induction n with
    | zero => intro z h; omega
    | succ n ih =>
      intro z h
      rcases tc z with ⟨i,rfl⟩|⟨u,arc,tree⟩
      · exact ⟨i,.refl,fun y p => .inr p⟩
      have zu : reach G z u := .single arc
      have lt := smaller G z u zu (G.proper _ _ arc)
      obtain ⟨i,path,prop⟩ := ih u (by omega)
      refine ⟨i,zu.trans path,fun y hy => ?_⟩
      rcases prop y hy with uy|yu
      · exact .inl (zu.trans uy)
      by_cases eq : y = u
      · exact .inl (eq.symm ▸ zu)
      obtain ⟨v,yv,vu⟩ := lastStep G y u yu eq
      have vz : v = z := by
        by_contra ne
        exact tree ⟨v,z,vu,arc,ne⟩
      exact .inr (vz ▸ yv)
  exact go (size G x + 1) x (by omega)

theorem comparable {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (tc : treeChild G) :
    PCC G := by
  intro x y sub
  obtain ⟨i,p,w⟩ := witness G tc y
  have m := sub (show i ∈ cl G y from mem_filter.mpr ⟨mem_univ _,p⟩)
  exact (w x (mem_filter.mp m).2).symm

theorem clockPath {V L : Type} (G : Net V L) (t : V → ℕ) (law : timeLaw G t)
    (x y : V) (h : reach G x y) : t x ≤ t y := by
  induction h with
  | refl => exact le_rfl
  | @tail u v p edge ih =>
    by_cases hv : hybrid G v
    · exact ih.trans (law _ _ edge |>.1 hv).le
    exact ih.trans (law _ _ edge |>.2 hv).le

theorem temporalCover {V L : Type} (G : Net V L) (t : V → ℕ)
    (law : timeLaw G t) (ns : noStack G) (x y : V) : ¬ extra G x y := by
  rintro ⟨arc,miss⟩
  apply miss
  refine ⟨.single arc,G.proper _ _ arc,?_⟩
  intro z xz zy
  by_cases eq : x = z
  · exact .inl eq
  by_cases eq' : z = y
  · exact .inr eq'
  obtain ⟨u,zu,uy⟩ := lastStep G z y zy eq'
  have xu := xz.trans zu
  have ne : x ≠ u := fun a => eq (G.anti _ _ xz (a.symm ▸ zu))
  have hy : hybrid G y := ⟨x,u,arc,uy,ne⟩
  obtain ⟨v,xv,vu⟩ := lastStep G x u xu ne
  have px := clockPath G t law x v xv
  have pv := (law _ _ vu).2 (fun hu => ns _ _ uy hu hy)
  have tx := (law x y arc).1 hy
  have tu := (law u y uy).1 hy
  omega

theorem unary {V L : Type} (G : Net V L) (tc : treeChild G) (bound : cap G 1) :
    noStack G := by
  intro x y arc hx hy
  rcases tc x with ⟨i,rfl⟩|⟨z,az,hz⟩
  · exact G.proper _ _ arc (G.terminal i _ (.single arc))
  have ne : y ≠ z := fun h => hz (h ▸ hy)
  have lim := bound x hx {y,z} (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact arc
    exact az)
  simp [ne] at lim

theorem timedMetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (tg : treeChild G) (th : treeChild H)
    (u : V → ℕ) (v : W → ℕ) (gu : timeLaw G u) (hv : timeLaw H v)
    (sg : noStack G) (sh : noStack H) : twice G H = 0 ↔ Iso G H := by
  exact semiRegular G H (comparable G tg) (comparable H th)
    (temporalCover G u gu sg) (temporalCover H v hv sh)

end RFOrder
