import Mathlib

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QuintetKernelChallenge

/-- The 15 binary unrooted trees on five ordered taxa. Coordinate i omits taxon i;
0,1,2 stand for ab|cd, ac|bd, ad|bc on the remaining sorted four taxa. -/
def word : Fin 15 → Fin 5 → Fin 3 :=
  ![![0, 0, 0, 2, 2],
    ![1, 1, 2, 0, 1],
    ![2, 2, 1, 1, 0],
    ![0, 0, 0, 1, 1],
    ![1, 1, 1, 0, 2],
    ![2, 2, 2, 2, 0],
    ![0, 0, 0, 0, 0],
    ![2, 1, 1, 1, 2],
    ![1, 2, 2, 2, 1],
    ![1, 1, 0, 0, 0],
    ![2, 0, 1, 1, 1],
    ![0, 2, 2, 2, 2],
    ![2, 2, 0, 0, 0],
    ![1, 0, 2, 1, 1],
    ![0, 1, 1, 2, 2]]

variable {X : Type*} [Fintype X] [DecidableEq X]

def outside (q : Finset X) : Finset X := Finset.univ \ q

/-- A fifth taxon whose quintet contains an error distinct from q. -/
noncomputable def contaminated (E : Finset (Finset X)) (q : Finset X) : Finset X := by
  classical
  exact (outside q).filter (fun x => ∃ e ∈ E.erase q, e ⊆ insert x q)

def voteSet (q : Finset X) (vote : X → Option (Fin 3)) (a : Fin 3) : Finset X :=
  (outside q).filter (fun x => vote x = some a)

/-- Necessary domain test; no truncated subtraction. -/
def Allowed (q : Finset X) (vote : X → Option (Fin 3))
    (observed : Fin 3) (k : ℕ) (a : Fin 3) : Prop :=
  (outside q).card + (if a = observed then 0 else 1) ≤
    (voteSet q vote a).card + k

end QuintetKernelChallenge

namespace QuintetKernelChallenge

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem local_distance :
    ∀ (a b : Fin 15) (i : Fin 5),
      (∀ j : Fin 5, j ≠ i → word a j = word b j) → a = b := by decide

theorem clean_vote_unique (a : Fin 15) (i : Fin 5) (q : Fin 5 → Fin 3)
    (h : ∀ j : Fin 5, j ≠ i → q j = word a j) :
    ∃! v : Fin 3, ∃ b : Fin 15,
      (∀ j : Fin 5, j ≠ i → q j = word b j) ∧ word b i = v := by
  refine ⟨word a i, ⟨a, h, rfl⟩, ?_⟩
  intro v hv
  obtain ⟨b, hb, hv⟩ := hv
  have heq : a = b := local_distance a b i
    (fun j hj => (h j hj).symm.trans (hb j hj))
  subst b
  exact hv.symm

theorem contaminating_taxon {e q : Finset X} {x : X}
    (he : e.card = q.card) (hne : e ≠ q) (hs : e ⊆ insert x q) : x ∈ e := by
  classical
  by_contra hx
  have hsub : e ⊆ q := by
    intro y hy
    rcases Finset.mem_insert.mp (hs hy) with h | h
    · exact False.elim (hx (by simpa [h] using hy))
    · exact h
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

theorem contamination_bound (E : Finset (Finset X)) (q : Finset X)
    (hE : ∀ e ∈ E, e.card = q.card) :
    (contaminated E q).card ≤ (E.erase q).card := by
  classical
  let C := contaminated E q
  have hW : ∀ x : ↥C, ∃ e ∈ E.erase q, e ⊆ insert x.val q := by
    intro x
    have hx : x.val ∈ contaminated E q := x.property
    unfold contaminated at hx
    exact (Finset.mem_filter.mp hx).2
  choose f hf hs using hW
  have hmem : ∀ x : ↥C, x.val ∈ f x := by
    intro x
    have h := Finset.mem_erase.mp (hf x)
    exact contaminating_taxon (hE (f x) h.2) h.1 (hs x)
  let g : ↥C → ↥(E.erase q) := fun x => ⟨f x, hf x⟩
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have heq : f x = f y := congrArg Subtype.val hxy
    have hx := hmem x
    rw [heq] at hx
    rcases Finset.mem_insert.mp (hs y hx) with h | h
    · exact h
    · have hc : x.val ∈ contaminated E q := x.property
      unfold contaminated at hc
      have ho := (Finset.mem_filter.mp hc).1
      have hn : x.val ∉ q := (Finset.mem_sdiff.mp ho).2
      exact False.elim (hn h)
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

theorem wrong_votes_le (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth a : Fin 3) (hne : a ≠ truth)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth) :
    (voteSet q vote a).card ≤ (contaminated E q).card := by
  classical
  apply Finset.card_le_card
  intro x hx
  have hv := Finset.mem_filter.mp hx
  by_contra h
  exact hne (Option.some.inj (hv.2.symm.trans (hclean x hv.1 h)))

theorem necessary_vote_bound (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth observed : Fin 3) (k : ℕ)
    (hE : ∀ e ∈ E, e.card = q.card) (hk : E.card ≤ k)
    (hm : q ∈ E ↔ truth ≠ observed)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth) :
    Allowed q vote observed k truth := by
  classical
  have hc := contamination_bound E q hE
  have hcov : outside q ⊆ contaminated E q ∪ voteSet q vote truth := by
    intro x hx
    by_cases h : x ∈ contaminated E q
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hclean x hx h⟩)
  have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have herase : (E.erase q).card ≤ E.card :=
    Finset.card_le_card (Finset.erase_subset _ _)
  by_cases h : truth = observed
  · simp only [Allowed, if_pos h, Nat.add_zero]
    omega
  · have hq : q ∈ E := hm.mpr h
    have hp : 0 < E.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hr := Finset.card_erase_of_mem hq
    simp only [Allowed, if_neg h]
    omega

theorem unique_domain (E : Finset (Finset X)) (q : Finset X)
    (vote : X → Option (Fin 3)) (truth observed : Fin 3) (k : ℕ)
    (hE : ∀ e ∈ E, e.card = q.card) (hk : E.card ≤ k)
    (hm : q ∈ E ↔ truth ≠ observed)
    (hclean : ∀ x ∈ outside q, x ∉ contaminated E q → vote x = some truth)
    (hn : 2 * k ≤ (outside q).card) :
    ∀ a : Fin 3, Allowed q vote observed k a ↔ a = truth := by
  classical
  intro a
  constructor
  · intro ha
    by_contra hne
    have hw := wrong_votes_le E q vote truth a hne hclean
    have hc := contamination_bound E q hE
    have herase : (E.erase q).card ≤ E.card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    by_cases ht : truth = observed
    · have hao : a ≠ observed := fun h => hne (h.trans ht.symm)
      simp only [Allowed, if_neg hao] at ha
      omega
    · have hq : q ∈ E := hm.mpr ht
      have hp : 0 < E.card := Finset.card_pos.mpr ⟨q, hq⟩
      have hr := Finset.card_erase_of_mem hq
      by_cases hao : a = observed
      · simp only [Allowed, if_pos hao, Nat.add_zero] at ha
        omega
      · simp only [Allowed, if_neg hao] at ha
        omega
  · intro h
    subst a
    exact necessary_vote_bound E q vote truth observed k hE hk hm hclean

end QuintetKernelChallenge
