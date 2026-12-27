module

public import FixedTreeParsimony.Tables

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Clocks

def below (E : Finset ℕ) (x : ℕ) := E.filter (· < x)
def region (E : Finset ℕ) (x : ℕ) := 2 * (below E x).card + if x ∈ E then 1 else 0

theorem bound (E : Finset ℕ) (x : ℕ) : region E x ≤ 2 * E.card := by
  have h : below E x ⊆ E := filter_subset _ _
  unfold region
  by_cases hx : x ∈ E
  · have hh : (below E x).card < E.card :=
      card_lt_card ⟨h,fun h' => (Nat.lt_irrefl _) (mem_filter.mp (h' hx)).2⟩
    rw [ite_eq_left hx]
    omega
  · have hh := card_le_card h
    rw [ite_eq_right hx]
    omega

theorem pinned {E : Finset ℕ} {x : ℕ} (h : x ∈ E) : region E x % 2 = 1 := by
  rw [region,ite_eq_left h]
  omega

theorem ordered (E : Finset ℕ) {x y : ℕ} (h : x < y) :
    region E x < region E y ∨ region E x = region E y ∧ region E x % 2 = 0 := by
  have hs : below E x ⊆ below E y := by
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hh,he.trans h⟩
  unfold region
  by_cases hx : x ∈ E
  · have hh : (below E x).card < (below E y).card :=
      card_lt_card ⟨hs,fun h' => (Nat.lt_irrefl x) (mem_filter.mp
        (h' (mem_filter.mpr ⟨hx,h⟩))).2⟩
    rw [ite_eq_left hx]
    omega
  · have hh := card_le_card hs
    rw [ite_eq_right hx]
    omega

variable {α : Type} {S : Finset α} {eq lt : α → α → Prop}

theorem compress (S : Finset α) {τ : α → ℕ} (h : clockCompatible τ eq lt) :
    ∃ b, bandsCompatible S b eq lt := by
  let E := S.image τ
  refine ⟨region E ∘ τ,fun v => (bound _ _).trans
    (Nat.mul_le_mul_left _ card_image_le),?_,?_,?_⟩
  · exact fun v hv => pinned (mem_image_of_mem _ hv)
  · exact fun u v he => congrArg (region E) (h.1 u v he)
  · exact fun u v he => ordered E (h.2 _ _ he)

theorem expand {depth : α → ℕ} {N : ℕ} (hd : ∀ v, depth v ≤ N)
    (ha : ∀ u v, lt u v → depth u < depth v)
    (hp : ∀ u v, eq u v → u ∈ S ∨ v ∈ S) {b}
    (h : bandsCompatible S b eq lt) : ∃ τ, clockCompatible τ eq lt := by
  let gap := fun v => if b v % 2 = 0 then depth v else 0
  let τ := fun v => b v * (N+1) + gap v
  refine ⟨τ,?_,?_⟩
  · intro u v he
    have hh := h.2.2.1 u v he
    have hx : b v % 2 = 1 := (hp u v he).elim (fun hu => hh ▸ h.2.1 u hu) (h.2.1 v)
    simp [τ,gap,hh,hx]
  · intro u v he
    rcases h.2.2.2 u v he with h|⟨hh,hx⟩
    · have h1 := Nat.mul_le_mul_right (N+1) h
      rw [Nat.succ_mul] at h1
      have h2 : gap u ≤ N := by unfold gap; split; exact hd u; omega
      unfold τ
      omega
    · have hv : b v % 2 = 0 := hh ▸ hx
      simpa [τ,gap,hh,hv] using ha u v he

end Clocks

end
end FixedTreeParsimony
