import SoftCluster.Closure
import SoftCluster.ExchangeDefs

/-! Minimal-cluster exchange for literal finite hierarchies.
This is a source-reviewed Lean draft; compilation is not claimed. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α]

theorem compatible_singleton (x : α) (B : Finset α) : Compatible {x} B := by
  by_cases hx : x ∈ B
  · exact Or.inl (by simpa using hx)
  · right; right
    exact Finset.disjoint_left.mpr (by simpa using hx)

theorem stable_singleton (F : Finset (Finset α)) (x : α) : Stable F {x} :=
  fun C _ => compatible_singleton x C

theorem stable_inter {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) : Stable F (A ∩ B) := by
  intro C hC
  rcases hA C hC with hAC | hCA | hd
  · exact Or.inl (Finset.inter_subset_left.trans hAC)
  · rcases hB C hC with hBC | hCB | hd
    · exact Or.inl (Finset.inter_subset_right.trans hBC)
    · exact Or.inr (Or.inl (Finset.subset_inter hCA hCB))
    · exact Or.inr (Or.inr (hd.mono_left Finset.inter_subset_right))
  · exact Or.inr (Or.inr (hd.mono_left Finset.inter_subset_left))

theorem stable_sdiff_of_crossing {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) (hcross : Crosses A B) :
    Stable F (A \ B) := by
  intro C hC
  rcases hA C hC with hAC | hCA | hd
  · exact Or.inl (Finset.sdiff_subset.trans hAC)
  · rcases hB C hC with hBC | hCB | hd
    · exact False.elim (hcross (Or.inr (Or.inl (hBC.trans hCA))))
    · right; right
      exact Finset.disjoint_left.mpr (by
        intro x hx hxc
        exact (Finset.mem_sdiff.mp hx).2 (hCB hxc))
    · right; left
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hCA hx, fun hxb =>
        Finset.disjoint_left.mp hd hxb hx⟩
  · exact Or.inr (Or.inr (hd.mono_left Finset.sdiff_subset))

/-- A minimal nontrivial stable cluster with at least three taxa is strong:
it cannot cross any other stable cluster. -/
theorem minimal_large_is_strong {F : Finset (Finset α)} {A B : Finset α}
    (hA : MinimalNontrivial F A) (hcard : 3 ≤ A.card) (hB : Stable F B) :
    Compatible A B := by
  by_contra hc
  have hi : (A ∩ B).card ≤ 1 := by
    by_contra hn
    have heq := hA.2.2 (A ∩ B) (stable_inter hA.1 hB) (by omega)
      Finset.inter_subset_left
    apply hc
    left
    rw [← heq]
    exact Finset.inter_subset_right
  have hd : (A \ B).card ≤ 1 := by
    by_contra hn
    have heq := hA.2.2 (A \ B) (stable_sdiff_of_crossing hA.1 hB hc)
      (by omega) Finset.sdiff_subset
    apply hc
    right; right
    rw [← heq]
    exact Finset.sdiff_disjoint
  have he := Finset.card_sdiff_add_card_inter A B
  omega

section Move
variable [Fintype α]

@[simp] theorem mem_move (a b x : α) (B : Finset α) :
    x ∈ move a b B ↔ (if x = b then a else x) ∈ B := by
  simp [move]

theorem move_compatible (a b : α) {B C : Finset α}
    (h : Compatible B C) : Compatible (move a b B) (move a b C) := by
  rcases h with h | h | h
  · left
    intro x hx
    exact (mem_move a b x C).mpr (h ((mem_move a b x B).mp hx))
  · right; left
    intro x hx
    exact (mem_move a b x B).mpr (h ((mem_move a b x C).mp hx))
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((mem_move a b x B).mp hx)
      ((mem_move a b x C).mp hy)

theorem move_fixed {a b : α} {C : Finset α} (h : a ∈ C ↔ b ∈ C) :
    move a b C = C := by
  ext x
  by_cases hx : x = b
  · subst x; simpa using h
  · simp [hx]

theorem pair_twins {a b : α} {C : Finset α}
    (h : Compatible {a, b} C) :
    (a ∈ C ↔ b ∈ C) ∨ C = {a} ∨ C = {b} := by
  rcases h with hp | hp | hd
  · left
    exact ⟨fun _ => hp (by simp), fun _ => hp (by simp)⟩
  · by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · exact Or.inl ⟨fun _ => hb, fun _ => ha⟩
      · right; left
        ext x
        constructor
        · intro hx
          have hm := hp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hxa | hxb
          · simpa [hxa]
          · exact False.elim (hb (hxb ▸ hx))
        · intro hx
          simp only [Finset.mem_singleton] at hx
          simpa [hx] using ha
    · by_cases hb : b ∈ C
      · right; right
        ext x
        constructor
        · intro hx
          have hm := hp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hxa | hxb
          · exact False.elim (ha (hxa ▸ hx))
          · simpa [hxb]
        · intro hx
          simp only [Finset.mem_singleton] at hx
          simpa [hx] using hb
      · exact Or.inl ⟨fun h => False.elim (ha h), fun h => False.elim (hb h)⟩
  · left
    constructor
    · intro ha
      exact False.elim (Finset.disjoint_left.mp hd (by simp) ha)
    · intro hb
      exact False.elim (Finset.disjoint_left.mp hd (by simp) hb)

theorem move_stable {F : Finset (Finset α)} {a b : α} {B : Finset α}
    (hp : Stable F {a, b}) (hB : Stable F B) : Stable F (move a b B) := by
  intro C hC
  rcases pair_twins (hp C hC) with h | h | h
  · have hm := move_compatible a b (hB C hC)
    rwa [move_fixed h] at hm
  · rw [h]
    exact compatible_symm (compatible_singleton a _)
  · rw [h]
    exact compatible_symm (compatible_singleton b _)

theorem move_erase (a b : α) (B : Finset α) :
    (move a b B).erase b = B.erase b := by
  ext x
  by_cases hx : x = b
  · simp [hx]
  · simp [hx]

@[simp] theorem move_univ (a b : α) : move a b Finset.univ = Finset.univ := by
  ext x; simp

theorem move_singleton_anchor {a b : α} (hab : a ≠ b) :
    move a b {a} = {a, b} := by
  ext x
  by_cases hx : x = b
  · simp [hx]
  · simp [hx]

theorem move_singleton_other {a b x : α} (hxa : x ≠ a) (hxb : x ≠ b) :
    move a b {x} = {x} := by
  apply move_fixed
  simp [Ne.symm hxa, Ne.symm hxb]

theorem move_pair_membership {a b : α} (hab : a ≠ b) (B : Finset α) :
    a ∈ move a b B ↔ b ∈ move a b B := by
  simp [hab]

theorem no_anchor_singleton_in_image {a b : α} (hab : a ≠ b)
    (H : Finset (Finset α)) : {a} ∉ H.image (move a b) := by
  rintro hm
  rcases Finset.mem_image.mp hm with ⟨B, _, he⟩
  have hh := (move_pair_membership hab B).mp
  have hba : b ∈ ({a} : Finset α) := he ▸ hh (by rw [he]; simp)
  simpa [Ne.symm hab] using hba

theorem no_moved_singleton_in_image {a b : α} (hab : a ≠ b)
    (H : Finset (Finset α)) : {b} ∉ H.image (move a b) := by
  rintro hm
  rcases Finset.mem_image.mp hm with ⟨B, _, he⟩
  have hh := (move_pair_membership hab B).mpr
  have hab' : a ∈ ({b} : Finset α) := he ▸ hh (by rw [he]; simp)
  simpa [hab] using hab'

end Move

/-- There is at most one nonempty hierarchy edge whose endpoints differ only
by the leaf `b`. This is the entire cardinality issue in the pair exchange. -/
theorem unique_erase_upper {H : Finset (Finset α)} (hH : Hierarchy H)
    (hempty : ∅ ∉ H) {b : α} {P Q : Finset α}
    (hP : P ∈ H) (hbP : b ∈ P) (heP : P.erase b ∈ H)
    (hQ : Q ∈ H) (hbQ : b ∈ Q) (heQ : Q.erase b ∈ H) : P = Q := by
  have hpnon : (P.erase b).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he; exact hempty (he ▸ heP)
  have hqnon : (Q.erase b).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he; exact hempty (he ▸ heQ)
  have upper_le : ∀ U V : Finset α, U ∈ H → V ∈ H →
      b ∈ U → V.erase b ∈ H → (U.erase b).Nonempty → U ⊆ V → V ⊆ U := by
    intro U V hU hV hbU heV hUn hUV
    rcases hH (V.erase b) heV U hU with h | h | h
    · intro x hx
      by_cases hxb : x = b
      · simpa [hxb] using hbU
      · exact h (Finset.mem_erase.mpr ⟨hxb, hx⟩)
    · exact False.elim (Finset.notMem_erase b V (h hbU))
    · rcases hUn with ⟨x, hx⟩
      have hxU := (Finset.mem_erase.mp hx).2
      have hxV : x ∈ V.erase b := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, hUV hxU⟩
      exact False.elim (Finset.disjoint_left.mp h hxV hxU)
  rcases hH P hP Q hQ with h | h | h
  · exact Finset.Subset.antisymm h (upper_le P Q hP hQ hbP heQ hpnon h)
  · exact Finset.Subset.antisymm (upper_le Q P hQ hP hbQ heP hqnon h) h
  · exact False.elim (Finset.disjoint_left.mp h hbP hbQ)

theorem erase_equal_same_membership {B C : Finset α} {b : α}
    (he : B.erase b = C.erase b) (hb : b ∈ B ↔ b ∈ C) : B = C := by
  ext x
  by_cases hx : x = b
  · simpa [hx] using hb
  · have hh := Finset.ext_iff.mp he x
    simpa [hx] using hh

theorem erase_collision_upper {H : Finset (Finset α)} {b : α}
    {B C : Finset α} (hB : B ∈ H) (hC : C ∈ H)
    (he : B.erase b = C.erase b) (hne : B ≠ C) :
    (b ∈ B ∧ B.erase b ∈ H) ∨ (b ∈ C ∧ C.erase b ∈ H) := by
  by_cases hb : b ∈ B
  · by_cases hc : b ∈ C
    · exact False.elim (hne (erase_equal_same_membership he ⟨fun _ => hc, fun _ => hb⟩))
    · left; refine ⟨hb, ?_⟩
      simpa [he, Finset.erase_eq_of_notMem hc] using hC
  · by_cases hc : b ∈ C
    · right; refine ⟨hc, ?_⟩
      simpa [← he, Finset.erase_eq_of_notMem hb] using hB
    · exact False.elim (hne (erase_equal_same_membership he
        ⟨fun h => False.elim (hb h), fun h => False.elim (hc h)⟩))

section Exchange
variable [Fintype α]

theorem move_image_card {H : Finset (Finset α)} (hH : Hierarchy H)
    (hempty : ∅ ∉ H) (a b : α) :
    H.card ≤ (H.image (move a b)).card + 1 := by
  classical
  by_cases hd : ∃ D ∈ H, b ∈ D ∧ D.erase b ∈ H
  · rcases hd with ⟨D, hD, hbD, heD⟩
    have hinj : Set.InjOn (move a b) ↑(H.erase D) := by
      intro B hB C hC he
      have hBH := (Finset.mem_erase.mp hB).2
      have hCH := (Finset.mem_erase.mp hC).2
      by_contra hne
      have he' : B.erase b = C.erase b := by
        have hh := congrArg (fun S : Finset α => S.erase b) he
        simpa only [move_erase] using hh
      rcases erase_collision_upper hBH hCH he' hne with hh | hh
      · have hBD := unique_erase_upper hH hempty hBH hh.1 hh.2 hD hbD heD
        exact (Finset.mem_erase.mp hB).1 hBD
      · have hCD := unique_erase_upper hH hempty hCH hh.1 hh.2 hD hbD heD
        exact (Finset.mem_erase.mp hC).1 hCD
    have hcount := Finset.card_image_of_injOn hinj
    have hmono : ((H.erase D).image (move a b)).card ≤ (H.image (move a b)).card := by
      apply Finset.card_le_card
      exact Finset.image_subset_image (Finset.erase_subset D H)
    have herase := Finset.card_erase_add_one hD
    omega
  · have hinj : Set.InjOn (move a b) ↑H := by
      intro B hB C hC he
      by_contra hne
      have he' : B.erase b = C.erase b := by
        have hh := congrArg (fun S : Finset α => S.erase b) he
        simpa only [move_erase] using hh
      rcases erase_collision_upper hB hC he' hne with hh | hh
      · exact hd ⟨B, hB, hh⟩
      · exact hd ⟨C, hC, hh⟩
    have hcount := Finset.card_image_of_injOn hinj
    omega

theorem moved_card {H : Finset (Finset α)} (hH : Hierarchy H)
    (hempty : ∅ ∉ H) {a b : α} (hab : a ≠ b) :
    H.card ≤ (movedHierarchy a b H).card := by
  classical
  have ha : {a} ∉ (H.image (move a b)).erase ∅ := by
    intro h; exact no_anchor_singleton_in_image hab H (Finset.mem_of_mem_erase h)
  have hb : {b} ∉ (H.image (move a b)).erase ∅ := by
    intro h; exact no_moved_singleton_in_image hab H (Finset.mem_of_mem_erase h)
  have habs : ({a} : Finset α) ≠ {b} := by
    intro h
    have : a ∈ ({b} : Finset α) := h ▸ (by simp)
    exact hab (Finset.mem_singleton.mp this)
  have hia : {a} ∉ insert {b} ((H.image (move a b)).erase ∅) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨habs, ha⟩
  have hc := move_image_card hH hempty a b
  have he := Finset.pred_card_le_card_erase
    (s := H.image (move a b)) (a := (∅ : Finset α))
  unfold movedHierarchy
  rw [Finset.card_insert_of_notMem hia, Finset.card_insert_of_notMem hb]
  omega

theorem moved_admissible {F H : Finset (Finset α)} (hH : Admissible F H)
    {a b : α} (hab : a ≠ b) (hp : Stable F {a, b}) :
    Admissible F (movedHierarchy a b H) := by
  classical
  have hmem : ∀ C ∈ movedHierarchy a b H,
      C = {a} ∨ C = {b} ∨ ∃ B ∈ H, move a b B = C := by
    intro C hC
    rcases Finset.mem_insert.mp hC with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_image.mp (Finset.mem_of_mem_erase h)))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro C hC D hD
    rcases hmem C hC with rfl | rfl | ⟨B, hB, rfl⟩
    · exact compatible_singleton a D
    · exact compatible_singleton b D
    · rcases hmem D hD with rfl | rfl | ⟨E, hE, rfl⟩
      · exact compatible_symm (compatible_singleton a _)
      · exact compatible_symm (compatible_singleton b _)
      · exact move_compatible a b (hH.1.1 B hB E hE)
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · intro he
      have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
      simpa [he] using ha
    · exact Finset.mem_image.mpr ⟨Finset.univ, hH.1.2.1, move_univ a b⟩
  · intro x
    by_cases hxa : x = a
    · subst x; exact Finset.mem_insert_self _ _
    · by_cases hxb : x = b
      · subst x; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        refine ⟨by simp, ?_⟩
        exact Finset.mem_image.mpr ⟨{x}, hH.1.2.2 x, move_singleton_other hxa hxb⟩
  · simp [movedHierarchy]
  · intro C hC
    rcases hmem C hC with rfl | rfl | ⟨B, hB, rfl⟩
    · exact stable_singleton F a
    · exact stable_singleton F b
    · exact move_stable hp (hH.2.2 B hB)

theorem pair_exchange {F H : Finset (Finset α)} (hH : Admissible F H)
    {a b : α} (hab : a ≠ b) (hp : Stable F {a, b}) :
    Admissible F (movedHierarchy a b H) ∧
      {a, b} ∈ movedHierarchy a b H ∧ H.card ≤ (movedHierarchy a b H).card := by
  refine ⟨moved_admissible hH hab hp, ?_, moved_card hH.1.1 hH.2.1 hab⟩
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  apply Finset.mem_erase.mpr
  refine ⟨by simp, ?_⟩
  exact Finset.mem_image.mpr ⟨{a}, hH.1.2.2 a, move_singleton_anchor hab⟩

/-- Any chosen minimal nontrivial common soft cluster can be inserted into an
admissible hierarchy without reducing its number of clusters. -/
theorem minimal_exchange (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, Admissible F K ∧ A ∈ K ∧ H.card ≤ K.card := by
  classical
  by_cases hlarge : 3 ≤ A.card
  · refine ⟨insert A H, ?_, Finset.mem_insert_self _ _, Finset.card_le_card (Finset.subset_insert _ _)⟩
    refine ⟨⟨?_, Finset.mem_insert_of_mem hH.1.2.1,
      fun x => Finset.mem_insert_of_mem (hH.1.2.2 x)⟩, ?_, ?_⟩
    · intro B hB C hC
      rcases Finset.mem_insert.mp hB with hBA | hB
      · subst B
        rcases Finset.mem_insert.mp hC with hCA | hC
        · subst C
          exact compatible_refl A
        · exact minimal_large_is_strong hA hlarge (hH.2.2 C hC)
      · rcases Finset.mem_insert.mp hC with hCA | hC
        · subst C
          exact compatible_symm (minimal_large_is_strong hA hlarge (hH.2.2 B hB))
        · exact hH.1.1 B hB C hC
    · intro he
      rcases Finset.mem_insert.mp he with he | he
      · have hz : A.card = 0 := by rw [← he]; simp
        omega
      · exact hH.2.1 he
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hA.1
      · exact hH.2.2 C hC
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_distinct_of_card hA.2.1
    have hsub : ({a, b} : Finset α) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have heq : ({a, b} : Finset α) = A := by
      apply Finset.eq_of_subset_of_card_le hsub
      have hc : A.card ≤ 2 := by omega
      simpa [hab] using hc
    have hp : Stable F {a, b} := heq.symm ▸ hA.1
    have hh := pair_exchange hH hab hp
    exact ⟨movedHierarchy a b H, hh.1, heq ▸ hh.2.1, hh.2.2⟩

/-- Every minimal nontrivial stable cluster belongs to a maximum hierarchy.
The conclusion preserves any supplied maximum objective value. -/
theorem maximum_contains_minimal (F H : Finset (Finset α))
    (hH : MaximumHierarchy F H) (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, MaximumHierarchy F K ∧ A ∈ K ∧ K.card = H.card := by
  obtain ⟨K, hK, hAK, hcard⟩ := minimal_exchange F H hH.1 A hA
  have heq : K.card = H.card := Nat.le_antisymm (hH.2 K hK) hcard
  refine ⟨K, ⟨hK, ?_⟩, hAK, heq⟩
  intro L hL
  rw [heq]
  exact hH.2 L hL

end Exchange
end SoftCluster
