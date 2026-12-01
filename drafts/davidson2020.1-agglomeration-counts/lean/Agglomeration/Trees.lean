import Agglomeration.Enumeration

namespace Agglomeration
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Concrete degree on the induced vertex set. -/
theorem degree_induced (s : Finset V) (v : s) :
    (G.induce (s : Set V)).degree v = (neighbors G s v).card := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  let e : ((G.induce (s : Set V)).neighborSet v) ≃ (neighbors G s v) :=
    { toFun := fun w => ⟨w.1.1, (mem_neighbors G).mpr ⟨w.1.2, w.2⟩⟩
      invFun := fun w => ⟨⟨w.1, ((mem_neighbors G).mp w.2).1⟩,
        ((mem_neighbors G).mp w.2).2⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  simpa using Fintype.card_congr e

/-- Removing a vertex of degree at most one preserves a nonempty tree. -/
theorem tree_erase {s : Finset V} {v : V} (hT : TreeOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : TreeOn G (s.erase v) := by
  classical
  obtain ⟨hvs, hdeg⟩ := (mem_leaves G).mp hv
  let H := G.induce (s : Set V)
  let x : s := ⟨v, hvs⟩
  haveI : Nontrivial (s : Type _) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  have hpos : 0 < H.degree x := hT.connected.preconnected.degree_pos_of_nontrivial x
  have hd : H.degree x = 1 := by
    rw [degree_induced] at hpos ⊢
    change 0 < (neighbors G s v).card at hpos
    change (neighbors G s v).card = 1
    omega
  have ht : (H.induce ({x}ᶜ : Set s)).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd, hT.isAcyclic.induce _⟩
  let e : H.induce ({x}ᶜ : Set s) ≃g G.induce (s.erase v : Set V) :=
    { toEquiv :=
        { toFun := fun y => ⟨y.1.1, by
            apply Finset.mem_erase.mpr
            exact ⟨fun he => y.2 (by apply Subtype.ext; exact he), y.1.2⟩⟩
          invFun := fun y => ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, by
            intro he
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val he)⟩
          left_inv := by intro y; rfl
          right_inv := by intro y; rfl }
      map_rel_iff' := by intro a b; rfl }
  exact e.isTree_iff.mp ht

/-- Tree degree sums in the concrete Finset representation. -/
theorem tree_degree_sum {s : Finset V} (hT : TreeOn G s) :
    ∑ v ∈ s, (neighbors G s v).card = 2 * (s.card - 1) := by
  classical
  have he : (G.induce (s : Set V)).edgeFinset.card + 1 = Fintype.card ↥s :=
    hT.card_edgeFinset
  have hd : (∑ v : s, (G.induce (s : Set V)).degree v) =
      2 * (G.induce (s : Set V)).edgeFinset.card :=
    (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges
  have hconvert : (∑ v : s, (G.induce (s : Set V)).degree v) =
      ∑ v ∈ s, (neighbors G s v).card := by
    simp_rw [degree_induced]
    exact Finset.sum_attach s (fun v => (neighbors G s v).card)
  rw [hconvert] at hd
  simp only [Fintype.card_coe] at he
  omega

/-- Every vertex of a nontrivial tree has positive degree. -/
theorem tree_degree_pos {s : Finset V} (hT : TreeOn G s)
    (hsize : 2 ≤ s.card) {v : V} (hv : v ∈ s) : 1 ≤ (neighbors G s v).card := by
  classical
  haveI : Nontrivial (s : Type _) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  have hp := hT.connected.preconnected.degree_pos_of_nontrivial (⟨v, hv⟩ : s)
  rw [degree_induced] at hp
  exact hp

/-- The tree leaf identity: two leaves plus one for each unit of degree above two. -/
theorem leaf_excess {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 + ∑ v ∈ s, ((neighbors G s v).card - 2) := by
  have hpoint (v : V) (hv : v ∈ s) :
      (neighbors G s v).card + (if (neighbors G s v).card ≤ 1 then 1 else 0) =
        2 + ((neighbors G s v).card - 2) := by
    have hp := tree_degree_pos G hT hsize hv
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  have hleaf : (∑ v ∈ s, if (neighbors G s v).card ≤ 1 then 1 else 0) =
      (leaves G s).card := by simp [leaves, Finset.sum_filter]
  rw [hleaf, tree_degree_sum G hT] at hsum
  omega

/-- A nontrivial tree has at least two admissible first removals. -/
theorem two_le_leaves {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    2 ≤ (leaves G s).card := by rw [leaf_excess G hT hsize]; omega

/-- Equality in the two-leaf bound characterizes paths. -/
theorem two_leaves_iff_path {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 ↔ PathOn G s := by
  rw [leaf_excess G hT hsize]
  constructor
  · intro h
    refine ⟨hT, fun v hv => ?_⟩
    have hzero : ∑ w ∈ s, ((neighbors G s w).card - 2) = 0 := by omega
    have hz := (Finset.sum_eq_zero_iff).mp hzero v hv
    omega
  · rintro ⟨_, h⟩
    have hz : ∑ v ∈ s, ((neighbors G s v).card - 2) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact Nat.sub_eq_zero_of_le (h v hv)
    simp [hz]

/-- Leaf removal from a path yields a path whenever vertices remain. -/
theorem path_erase {s : Finset V} {v : V} (hP : PathOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : PathOn G (s.erase v) := by
  refine ⟨tree_erase G hP.1 hsize hv, fun w hw => ?_⟩
  have hs : neighbors G (s.erase v) w ⊆ neighbors G s w := by
    intro z hz
    obtain ⟨hz, ha⟩ := (mem_neighbors G).mp hz
    exact (mem_neighbors G).mpr ⟨(Finset.mem_erase.mp hz).2, ha⟩
  exact (Finset.card_le_card hs).trans (hP.2 w (Finset.mem_erase.mp hw).2)

/-- Sharp lower bound, on arbitrary finite internal trees. -/
theorem count_lower {s : Finset V} (hT : TreeOn G s) :
    2 ^ (s.card - 1) ≤ count G s := by
  classical
  suffices h : ∀ n, ∀ s : Finset V, s.card = n → TreeOn G s →
      2 ^ (s.card - 1) ≤ count G s by exact h _ s rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s hn hT
      haveI : Nonempty (s : Type _) := hT.connected.nonempty
      have hnon : s.Nonempty := by
        obtain ⟨v⟩ := ‹Nonempty (s : Type _)›
        exact ⟨v, v.2⟩
      by_cases hsmall : s.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsmall
        simp
      · have hsize : 2 ≤ s.card := by have := Finset.card_pos.mpr hnon; omega
        have hchild : ∀ v ∈ leaves G s, 2 ^ (s.card - 2) ≤ count G (s.erase v) := by
          intro v hv
          have hvs := (mem_leaves G).mp hv |>.1
          have hc := Finset.card_erase_of_mem hvs
          have ht := tree_erase G hT hsize hv
          have hlt : (s.erase v).card < n := by omega
          have hh := ih (s.erase v).card hlt (s.erase v) rfl ht
          simpa [hc, Nat.sub_sub] using hh
        have hl := two_le_leaves G hT hsize
        calc
          2 ^ (s.card - 1) = 2 * 2 ^ (s.card - 2) := by
            have hp : s.card - 1 = (s.card - 2) + 1 := by omega
            rw [hp, pow_succ]; omega
          _ ≤ (leaves G s).card * 2 ^ (s.card - 2) := Nat.mul_le_mul_right _ hl
          _ = ∑ _v ∈ leaves G s, 2 ^ (s.card - 2) := by simp
          _ ≤ ∑ v ∈ leaves G s, count G (s.erase v) := Finset.sum_le_sum hchild
          _ = count G s := (count_recurrence G hnon).symm

/-- Paths attain the lower bound at every size. -/
theorem count_path {s : Finset V} (hP : PathOn G s) :
    count G s = 2 ^ (s.card - 1) := by
  classical
  suffices h : ∀ n, ∀ s : Finset V, s.card = n → PathOn G s →
      count G s = 2 ^ (s.card - 1) by exact h _ s rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s hn hP
      haveI : Nonempty (s : Type _) := hP.1.connected.nonempty
      have hnon : s.Nonempty := by
        obtain ⟨v⟩ := ‹Nonempty (s : Type _)›
        exact ⟨v, v.2⟩
      by_cases hsmall : s.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsmall
        simp
      · have hsize : 2 ≤ s.card := by have := Finset.card_pos.mpr hnon; omega
        have hc : ∀ v ∈ leaves G s, count G (s.erase v) = 2 ^ (s.card - 2) := by
          intro v hv
          have hvs := (mem_leaves G).mp hv |>.1
          have he := Finset.card_erase_of_mem hvs
          have ht := path_erase G hP hsize hv
          have hlt : (s.erase v).card < n := by omega
          have hh := ih (s.erase v).card hlt (s.erase v) rfl ht
          simpa [he, Nat.sub_sub] using hh
        rw [count_recurrence G hnon]
        rw [Finset.sum_congr rfl hc]
        simp only [Finset.sum_const, smul_eq_mul]
        rw [(two_leaves_iff_path G hP.1 hsize).mpr hP]
        have hp : s.card - 1 = (s.card - 2) + 1 := by omega
        rw [hp, pow_succ]; omega

/-- Every nonpath internal tree has strictly more agglomeration orders. -/
theorem count_eq_lower_iff_path {s : Finset V} (hT : TreeOn G s) :
    count G s = 2 ^ (s.card - 1) ↔ PathOn G s := by
  classical
  constructor
  · intro heq
    haveI : Nonempty (s : Type _) := hT.connected.nonempty
    have hnon : s.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty (s : Type _)›
      exact ⟨v, v.2⟩
    by_cases hsmall : s.card = 1
    · refine ⟨hT, fun v hv => ?_⟩
      exact (Finset.card_le_card (Finset.filter_subset _ s)).trans (by omega)
    · have hsize : 2 ≤ s.card := by have := Finset.card_pos.mpr hnon; omega
      apply (two_leaves_iff_path G hT hsize).mp
      have hleaf := two_le_leaves G hT hsize
      have hchild : (leaves G s).card * 2 ^ (s.card - 2) ≤ count G s := by
        rw [count_recurrence G hnon]
        calc
          (leaves G s).card * 2 ^ (s.card - 2) =
              ∑ _v ∈ leaves G s, 2 ^ (s.card - 2) := by simp
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro v hv
            have ht := tree_erase G hT hsize hv
            have hl := count_lower G ht
            have hc := Finset.card_erase_of_mem ((mem_leaves G).mp hv |>.1)
            simpa [hc, Nat.sub_sub] using hl
      have hp : s.card - 1 = (s.card - 2) + 1 := by omega
      rw [heq, hp, pow_succ] at hchild
      have hpow : 0 < 2 ^ (s.card - 2) := pow_pos (by omega) _
      nlinarith
  · exact count_path G

end Agglomeration
