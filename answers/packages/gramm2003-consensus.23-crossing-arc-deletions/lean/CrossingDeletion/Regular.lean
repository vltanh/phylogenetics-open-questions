module
public import CrossingDeletion.Decode
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {f g : ℕ → Option ℕ} {X Y : Finset ℕ}

def functionalPair (s t : Word) (K i j : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ u v u' v', candidate s t K i u → candidate s t K j v →
    candidate s t K i u' → candidate s t K j v' →
    R u v → R u' v' → (u = u' ↔ v = v')

theorem word_unique (s t : Word) (K i j : ℕ) (ht : Valid t) (he : linked s K i j) :
    functionalPair s t K i j (fun u v => sameSide s t K i j u v True) := by
  intro u v u' v' a b c d h h'
  rcases he with close|arc|arc
  · have q := ((h.1 close).2 trivial)
    have r := ((h'.1 close).2 trivial)
    unfold steady at q r
    simp only at q r
    rw [← List.idxOf_inj a.1,← List.idxOf_inj b.1]
    omega
  · constructor
    · rintro rfl
      exact ht.2.2 _ a.1 _ b.1 _ d.1 (.inl (h.2.1 arc)) (.inl (h'.2.1 arc))
    rintro rfl
    exact ht.2.2 _ b.1 _ a.1 _ c.1 (.inr (h.2.1 arc)) (.inr (h'.2.1 arc))
  constructor
  · rintro rfl
    exact ht.2.2 _ a.1 _ b.1 _ d.1 (.inr (h.2.2 arc)) (.inr (h'.2.2 arc))
  rintro rfl
  exact ht.2.2 _ b.1 _ a.1 _ c.1 (.inl (h.2.2 arc)) (.inl (h'.2.2 arc))

theorem across_unique (s t : Word) (i j u v u' v' : ℕ)
    (a : u ∈ t.pos) (b : v ∈ s.pos)
    (h : opposite s t i j (some u) (some v) True)
    (h' : opposite s t i j (some u') (some v') True) : u = u' ↔ v = v' := by
  have h1 := h.2 trivial u v rfl rfl
  have h2 := h'.2 trivial u' v' rfl rfl
  unfold steady at *
  simp only at h1 h2
  rw [← List.idxOf_inj a,← List.idxOf_inj b]
  omega

theorem local_bounds (s t : Word) (K i : ℕ) (hs : Valid s) (hi : i ∈ s.pos) :
    (withinWord s K i).card + (otherWord s t K i).card ≤ 6*K + 3 ∧
    2 * (options s t K i).card + 1 ≤ 4*K + 3 := by
  let M := s.pos.toFinset.filter fun j => s.arc i j ∨ s.arc j i
  have hm : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact hs.2.2 i hi x (List.mem_toFinset.mp a) y (List.mem_toFinset.mp c) b d
  have sub : withinWord s K i ⊆ window s.pos (s.pos.idxOf i) (2*K) (2*K) ∪ M := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rcases b with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨a,z.symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,z⟩)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (window_card _ _ _ _) hm))
  have b : (otherWord s t K i).card ≤ K+K+1 := window_card _ _ _ _
  have c : (options s t K i).card ≤ (otherWord s t K i).card := by
    apply card_le_card
    intro x hx
    obtain ⟨z,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨z,v.2.2.symm⟩
  omega

end CrossingDeletion
