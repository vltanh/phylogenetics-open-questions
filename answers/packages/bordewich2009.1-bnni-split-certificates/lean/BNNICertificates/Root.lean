module
public import BNNICertificates.Kraft
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

def turn (n i : ℕ) (t : Side) := if i ∈ t then «universe» n \ t else t
def reroot (n i : ℕ) (F : Topology) := F.image (turn n i)
def crown (n i : ℕ) (F : Topology) := insert ((«universe» n).erase i) (reroot n i F)

theorem binary.anchor (h : binary n F) : 0 ∈ «universe» n :=
  mem_range.mpr (by have := h.1; omega)

theorem mem_turn (hj : j ∈ «universe» n) :
    j ∈ turn n i s ↔ ¬ (i ∈ s ↔ j ∈ s) := by
  by_cases e : i ∈ s <;> simp [turn,e,hj]

theorem binary.inject (h : binary n F) (i : ℕ) :
    Set.InjOn (turn n i) ↑F := by
  intro a ha b hb eq
  have sep := mem_turn (i := i) (s := a) h.anchor
  rw [eq,mem_turn h.anchor] at sep
  have ma := (h.2.2.1 a ha).2.1
  have mb := (h.2.2.1 b hb).2.1
  have ab : i ∈ a ↔ i ∈ b := by simpa [ma,mb] using sep.symm
  by_cases x : i ∈ a
  · rw [turn,ite_eq_left x,turn,ite_eq_left (ab.mp x)] at eq
    ext j
    by_cases u : j ∈ «universe» n
    · have z : j ∈ «universe» n \ a ↔ j ∈ «universe» n \ b := by rw [eq]
      exact not_iff_not.mp (by simpa [u] using z)
    exact iff_of_false (fun t => u ((h.2.2.1 _ ha).1 t)) (fun t => u ((h.2.2.1 _ hb).1 t))
  simpa [turn,x,mt ab.mpr x] using eq

theorem binary.turn_size (h : binary n F) (ht : t ∈ F) (i : ℕ) :
    turn n i t ⊆ («universe» n).erase i ∧
      2 ≤ (turn n i t).card ∧ (turn n i t).card ≤ n - 2 := by
  obtain ⟨sub,_,lo,hi⟩ := h.2.2.1 _ ht
  constructor
  · intro j hj
    have jn : j ∈ «universe» n := by
      unfold turn at hj
      split at hj
      · exact (mem_sdiff.mp hj).1
      exact sub hj
    exact mem_erase.mpr ⟨fun e => (mem_turn jn).mp hj (by rw [e]),jn⟩
  unfold turn
  split
  · rw [card_sdiff_of_subset sub,«universe»,card_range]
    omega
  exact ⟨lo,hi⟩

theorem binary.root_absent (h : binary n F) (hi : i ∈ «universe» n) :
    («universe» n).erase i ∉ reroot n i F := by
  intro m
  obtain ⟨t,ht,e⟩ := mem_image.mp m
  have u := (h.turn_size ht i).2.2
  rw [e,card_erase_of_mem hi,«universe»,card_range] at u
  have := h.1
  omega

theorem binary.rooted (h : binary n F) (hi : i ∈ «universe» n) :
    Family ((«universe» n).erase i) (crown n i F) := by
  let X := («universe» n).erase i
  have part (a) (ha : a ∈ crown n i F) : a ⊆ X ∧ 2 ≤ a.card := by
    rcases mem_insert.mp ha with e|m
    · subst a
      refine ⟨Subset.refl _,?_⟩
      rw [card_erase_of_mem hi,«universe»,card_range]
      have := h.1
      omega
    obtain ⟨t,ht,rfl⟩ := mem_image.mp m
    have u := h.turn_size ht i
    exact ⟨u.1,u.2.1⟩
  refine ⟨part,?_⟩
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|ma
  · exact .inr (.inl (part _ hb).1)
  rcases mem_insert.mp hb with rfl|mb
  · exact .inl (part _ ha).1
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ma
  obtain ⟨v,hv,rfl⟩ := mem_image.mp mb
  by_contra! bad
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp bad.1
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp bad.2.1
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp bad.2.2
  have xn := (mem_erase.mp ((part _ ha).1 hx)).2
  have yn := (mem_erase.mp ((part _ hb).1 hy)).2
  have zn := (mem_erase.mp ((part _ ha).1 hz)).2
  rw [mem_turn xn] at hx hx'
  rw [mem_turn yn] at hy hy'
  rw [mem_turn zn] at hz hz'
  have only : (∀ w, w ∈ u → w ∈ v) ∨ (∀ w, w ∈ v → w ∈ u) ∨
      (∀ w, w ∈ u → w ∉ v) := by
    rcases h.2.2.2 _ hu _ hv with k|k|k
    · exact .inl (fun _ hw => k hw)
    · exact .inr (.inl (fun _ hw => k hw))
    exact .inr (.inr (fun _ hw => disjoint_left.mp k hw))
  clear * - only hx hx' hy hy' hz hz'
  grind only

end BNNICertificates
