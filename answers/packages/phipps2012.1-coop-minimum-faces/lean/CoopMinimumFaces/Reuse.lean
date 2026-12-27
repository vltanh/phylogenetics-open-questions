module

public import CoopMinimumFaces.Geodesic

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {E Z V W : Finset (Set D)} {G : Finset (Finset (Set D))}

def fresh (M : CombinatorialMap D) (E : Finset (Set D)) : List D → ℕ
  | [] => 0
  | a :: p => (if edge M a ∈ E then 0 else 1) + fresh M E p

theorem fresh_add (M : CombinatorialMap D) (E : Finset (Set D)) (p q : List D) :
    fresh M E (p ++ q) = fresh M E p + fresh M E q := by
  induction p with
  | nil => simp [fresh]
  | cons a p ih => simp only [List.cons_append, fresh, ih, add_assoc]

theorem fresh_zero (h : links M p ⊆ E) : fresh M E p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [links_cons, insert_subset_iff] at h
    rw [fresh, ite_eq_left h.1, ih h.2, add_zero]

theorem count_fresh (M : CombinatorialMap D) (E : Finset (Set D)) (p : List D) :
    (links M p ∪ E).card ≤ E.card + fresh M E p := by
  induction p with
  | nil => simp [fresh]
  | cons a p ih =>
    rw [links_cons, insert_union, fresh]
    split
    · rename_i h
      rw [insert_eq_of_mem (mem_union_right _ h), zero_add]
      exact ih
    · have := card_insert_le (edge M a) (links M p ∪ E)
      omega

def reuse (M : CombinatorialMap D) (w : D → ℚ) (E : Finset (Set D)) (x : D)
    (p : List D) (y : D) : Prop :=
  geodesic M w x p y ∧ ∀ q, walk M x q y → total w q ≤ total w p → fresh M E p ≤ fresh M E q

theorem best.choose {c : ℚ} (h : best M w x y c) (E : Finset (Set D)) :
    ∃ p, reuse M w E x p y ∧ total w p = c := by
  have ex : ∃ k, ∃ p, walk M x p y ∧ total w p = c ∧ fresh M E p = k := by
    obtain ⟨p, hp, e⟩ := h.1
    exact ⟨_, p, hp, e, rfl⟩
  obtain ⟨p, hp, ep, he⟩ := Nat.find_spec ex
  refine ⟨p, ⟨⟨hp, fun q hq => ep ▸ h.2 _ hq⟩, ?_⟩, ep⟩
  intro q hq hle
  rw [he]
  exact Nat.find_min' ex ⟨q, hq, le_antisymm (hle.trans_eq ep) (h.2 _ hq), rfl⟩

theorem reuse.tail (h : reuse M w E x (a :: p) y) : reuse M w E (M.rev a) p y := by
  refine ⟨h.1.tail, fun q hq le => ?_⟩
  have hs := h.2 (a :: q) ⟨h.1.1.1, h.1.1.2.1, hq⟩ (add_le_add_right le _)
  rw [fresh, fresh] at hs
  exact le_of_add_le_add_left hs

theorem reuse.last_visit (h : reuse M w E x (a :: p) y) (ha : edge M a ∉ E)
    (hz : vertex M z ∈ sites M y p) (hq : walk M a q z) (hold : links M q ⊆ E)
    (hcheap : ∀ r, walk M a r z → total w q ≤ total w r) : False := by
  obtain ⟨l, r, rfl, hl, hr⟩ := h.1.1.2.2.split hz
  have hs := hcheap (a :: l) ⟨h.1.1.1, SameCycle.refl _ _, hl⟩
  have key := h.2 _ ((hq.start h.1.1.2.1).append hr)
    (by rw [← List.cons_append, total_append, total_append]; exact add_le_add_left hs _)
  rw [fresh, ite_eq_right ha, fresh_add, fresh_add, fresh_zero hold] at key
  omega

def covered (G : Finset (Finset (Set D))) := G.biUnion id

def touched (G : Finset (Finset (Set D))) (Z : Finset (Set D)) :=
  G.filter (fun V => ¬ Disjoint V Z)

def allowance (G : Finset (Finset (Set D))) (Z : Finset (Set D)) :=
  (Z \ covered G).card + (touched G Z).card

theorem touched_subset (h : V ⊆ W) : touched G V ⊆ touched G W := by
  intro g hg
  obtain ⟨hg, hv⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hg, fun h' => hv (Disjoint.mono_right h h')⟩

theorem allowance_mono (G : Finset (Finset (Set D))) (h : V ⊆ W) :
    allowance G V ≤ allowance G W :=
  add_le_add (card_le_card (sdiff_subset_sdiff h (Subset.refl _)))
    (card_le_card (touched_subset h))

theorem allowance_step (G : Finset (Finset (Set D))) {v : Set D}
    (hv : v ∉ Z) (hl : ∀ V ∈ G, v ∈ V → Disjoint V Z) :
    allowance G Z + 1 ≤ allowance G (insert v Z) := by
  let W := insert v Z
  have sub : Z ⊆ W := subset_insert _ _
  have h1 := sdiff_subset_sdiff sub (Subset.refl (covered G))
  have h2 := touched_subset (G := G) sub
  have a := card_le_card h1
  have b := card_le_card h2
  change allowance G Z + 1 ≤ allowance G W
  unfold allowance
  by_cases he : v ∈ covered G
  · obtain ⟨V, hV, hv'⟩ := mem_biUnion.mp he
    have step := card_lt_card ((ssubset_iff_of_subset h2).mpr
      ⟨V, mem_filter.mpr ⟨hV, not_disjoint_iff.mpr ⟨_, hv', mem_insert_self _ _⟩⟩,
        fun h => (mem_filter.mp h).2 (hl V hV hv')⟩)
    omega
  · have step := card_lt_card ((ssubset_iff_of_subset h1).mpr
      ⟨v, mem_sdiff.mpr ⟨mem_insert_self _ _, he⟩, fun h => hv (mem_sdiff.mp h).1⟩)
    omega

theorem reuse.cost (h : reuse M w E x p y) (hw : Lengths M w)
    (hc : ∀ V ∈ G, convex M w E V) :
    fresh M E p + 1 ≤ allowance G (sites M y p) := by
  induction p generalizing x with
  | nil =>
    have step := allowance_step (Z := ∅) (v := vertex M y) G (by simp) (by simp)
    simpa [fresh, sites, allowance, touched] using step
  | cons a p ih =>
    have b := ih h.tail
    rw [fresh, sites]
    split
    · rw [zero_add]
      exact b.trans (allowance_mono _ (subset_insert _ _))
    · rename_i ha
      have last : vertex M a ∉ sites M y p := fun hz =>
        h.last_visit ha hz (walk.refl _ _) (by simp) (fun _ hq => hq.cost_nonneg hw)
      have free : ∀ V ∈ G, vertex M a ∈ V → Disjoint V (sites M y p) := by
        intro V hv e
        rw [disjoint_left]
        intro v hv' hv''
        obtain ⟨z, rfl, _⟩ := site_repr hv''
        obtain ⟨q, hq, hg⟩ := hc _ hv e hv'
        exact h.last_visit ha hv'' hg.1 hq hg.2
      have := allowance_step G last free
      omega

end
end CoopMinimumFaces
