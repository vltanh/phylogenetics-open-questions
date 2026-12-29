module

public import DominantTaxa.LayoutDefs
public import DominantTaxa.Results

@[expose] public section
namespace DominantTaxa

noncomputable section

open Finset

variable {P : Table} {X C : Nodes} {a b c : ℕ}

/-- A taxon with no missing displayed rows dominates every SN-set containing it. -/
theorem clean_rep {N : Network X} (d : Dense P X) (fit : Covers N P) (clean : ReflectsAt N P a)
    (g : SN P X C) (i : a ∈ C) : Represents P X C a := by
  refine ⟨i, ?_⟩
  intro b j u hu v hv
  obtain ⟨uX,uC⟩ := mem_sdiff.mp hu
  obtain ⟨vX,vC⟩ := mem_sdiff.mp hv
  have au : a ≠ u := by rintro rfl; contradiction
  have av : a ≠ v := by rintro rfl; contradiction
  have bu : b ≠ u := by rintro rfl; contradiction
  constructor
  · intro h
    obtain ⟨F,sw,z,zV,m,n,o⟩ := fit b (g.2.1 j) u uX v vX h
    have uv : u ≠ v := by rintro rfl; contradiction
    refine (clean u uX v vX au av uv).1 ⟨F,sw,z,zV,?_,n,o⟩
    by_contra p
    have ab : a ≠ b := by rintro rfl; contradiction
    exact g.2.2 b j a i u hu ((clean b (g.2.1 j) u uX ab au bu).2 ⟨F,sw,z,zV,m,n,p⟩)
  · intro h
    obtain ⟨F,sw,z,zV,m,n,o⟩ := fit u uX v vX b (g.2.1 j) h
    have uv := (d.2.1 u uX v vX b (g.2.1 j) h).1
    refine (clean u uX v vX au av uv).2 ⟨F,sw,z,zV,m,n,?_⟩
    intro p
    have ab : a ≠ b := by rintro rfl; contradiction
    exact g.2.2 a i b j u hu ((clean u uX b (g.2.1 j) au ab bu.symm).1 ⟨F,sw,z,zV,p,m,o⟩)

theorem clean_support {N : Network X} (d : Dense P X) (fit : Covers N P)
    (terminal : ∀ C, Good P X C → C = X ∨ C.card ≤ 1)
    (sn : SN P X C) (proper : C ≠ X) (many : 1 < C.card)
    (i : a ∈ C) : ¬ReflectsAt N P a := by
  intro e
  have r := clean_rep d fit e sn i
  exact (not_le.mpr many) ((terminal C ⟨sn,a,r⟩).resolve_left proper)

theorem follow_three (d : Dense P X) (i : a ∈ X) (j : b ∈ X) (l : c ∈ X)
    (h : Follow P X a b) (g : Follow P X b c) (e : a ≠ c) :
    P b c a ∧ ¬P a b c ∧ ¬P a c b := by
  have n : ¬P a b c := fun p => g.2.1 a i ((d.1 _ i _ j _ l).mp p)
  have m := h.2.1 c l
  exact ⟨((d.2.2 a i b j c l h.1 e g.1).resolve_left n).resolve_left m,n,m⟩

theorem branching_sn (d : Dense P X) (i : a ∈ X) (j : b ∈ X) (l : c ∈ X)
    (u : a ≠ b) (v : a ≠ c) (w : b ≠ c)
    (h : (Follow P X a b ∧ Follow P X a c) ∨ (Follow P X b a ∧ Follow P X c a)) :
    SN P X {a,b,c} := by
  refine ⟨by simp,insert_subset i (insert_subset j (singleton_subset_iff.mpr l)),?_⟩
  intro x hx y hy z hz p
  obtain ⟨k,n⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at n hx hy
  have aa (q : ℕ) (m : q ∈ X) : ¬P q z q := fun g => (d.2.1 q m z k q m g).2.1 rfl
  have r : (P a z c ↔ P b z c) ∧ (P c z a ↔ P c z b) := by
    rcases h with h|h
    · exact ⟨(h.1.2.2 z k c l n.1 n.2.1 v.symm w.symm).1,
        (h.1.2.2 c l z k v.symm w.symm n.1 n.2.1).2⟩
    exact ⟨(h.1.2.2 z k c l n.2.1 n.1 w.symm v.symm).1.symm,
      (h.1.2.2 c l z k w.symm v.symm n.2.1 n.1).2.symm⟩
  have s : (P a z b ↔ P c z b) ∧ (P b z a ↔ P b z c) := by
    rcases h with h|h
    · exact ⟨(h.2.2.2 z k b j n.1 n.2.2 u.symm w).1,
        (h.2.2.2 b j z k u.symm w n.1 n.2.2).2⟩
    exact ⟨(h.2.2.2 z k b j n.2.2 n.1 w u.symm).1.symm,
      (h.2.2.2 b j z k w u.symm n.2.2 n.1).2.symm⟩
  have e : ¬P a z b ∧ ¬P a z c ∧ ¬P b z a ∧ ¬P b z c ∧ ¬P c z a ∧ ¬P c z b := by
    rcases h with h|h
    · have e := h.1.2.1 z k
      have f := h.2.2.1 z k
      grind only
    have e := h.1.2.1 z k
    have f := h.2.2.1 z k
    grind only
  have := aa a i
  have := aa b j
  have := aa c l
  grind only

theorem insertion_rows {P : Table} {X C : Nodes} {a b t : ℕ} {f : ℕ → ℕ}
    (d : Dense P (insert t X)) (ind : C ⊆ insert t X)
    (i : a ∈ C) (j : b ∈ C) (q : t ∈ C) (fresh : t ∉ X)
    (ord : Set.InjOn f C) (lt : f a < f t) (later : f t < f b)
    (next : ∀ z ∈ C, f z ≤ f a ∨ f t ≤ f z)
    (adj : Follow P (insert t X) a t)
    (guarded : ∀ u ∈ C, ∀ v ∈ C, f u < f v → AnchorCandidate P (insert t X) u v)
    (external : ∀ z ∈ X, z ∉ C → (P a t z → P a b z) ∧ (P t z a → P b z a)) :
    InsertRows P P X a b t := by
  have aX := ind i
  have bX := ind j
  have middle (z) (p : z ∈ C) (notA : z ≠ a) (notT : z ≠ t) :
      f z < f a ∨ f t < f z := by
    have ne : f z ≠ f a := fun h => notA (ord p i h)
    have nt : f z ≠ f t := fun h => notT (ord p q h)
    have := next z p
    omega
  have aB : a ≠ b := by intro h; rw [h] at lt; omega
  refine ⟨fun _ _ _ _ _ _ h => h,?_,?_,?_,fun _ z => adj.2.1 _ (mem_insert_of_mem z)⟩
  · intro x u y v h g
    obtain ⟨w,l⟩ := adj.2.2 x (mem_insert_of_mem u) y (mem_insert_of_mem v) h
      (by rintro rfl; contradiction) g (by rintro rfl; contradiction)
    exact ⟨w.mpr,l.mpr⟩
  · intro z l h
    by_cases zC : z ∈ C
    case neg => exact (external _ l zC).1 h
    have zX := ind zC
    have e := d.2.1 _ aX _ (ind q) _ zX h
    rcases middle _ zC e.2.1.symm e.2.2.symm with left|right
    · have zb : z ≠ b := by rintro rfl; omega
      rcases d.2.2 _ aX _ bX _ zX aB e.2.1 zb.symm with h|h|h
      · exact h
      · exact False.elim (guarded _ zC _ j (by omega) _ aX ((d.1 _ aX _ zX _ bX).mp h))
      exact False.elim (guarded _ zC _ i left _ bX ((d.1 _ bX _ zX _ aX).mp h))
    exact False.elim (guarded _ i _ zC (by omega) _ (ind q) h)
  intro z l h
  by_cases zC : z ∈ C
  case neg => exact Or.inr ((external _ l zC).2 h)
  have zX := ind zC
  have e := d.2.1 _ (ind q) _ zX _ aX h
  rcases middle _ zC e.2.2 e.1.symm with left|right
  · exact False.elim (guarded _ zC _ i left _ (ind q) ((d.1 _ (ind q) _ zX _ aX).mp h))
  by_cases zb : z = b
  · exact Or.inl zb
  right
  rcases d.2.2 _ aX _ bX _ zX aB e.2.2.symm (Ne.symm zb) with h|h|h
  · exact False.elim (guarded _ i _ zC (by omega) _ bX h)
  · exact False.elim (guarded _ i _ j (by omega) _ zX h)
  exact h

end

end DominantTaxa
