import TripletRealization.Defs

namespace TripletRealization

open scoped BigOperators

theorem path_append {n : ℕ} {G : Graph n} {d a b c : V n}
    (p : PathAvoid G d a b) (q : PathAvoid G d b c) :
    PathAvoid G d a c := by
  revert c
  induction p with
  | nil _ => intro c q; exact q
  | cons ha hb hab p ih => intro c q; exact .cons ha hb hab (ih q)

theorem path_reverse {n : ℕ} {G : Graph n}
    (hsym : ∀ a b, Adj G a b → Adj G b a)
    {d a b : V n} (p : PathAvoid G d a b) :
    PathAvoid G d b a := by
  induction p with
  | nil ha => exact .nil ha
  | cons ha hb hab p ih =>
      exact path_append ih (.cons hb ha (hsym _ _ hab) (.nil ha))

theorem certificate_reaches_root {n : ℕ} {G : Graph n}
    {c : DeletionCertificate n} (hc : CertificateValid G c) (d : V n) :
    ∀ a, a ≠ d → PathAvoid G d a (c.root d) := by
  have aux : ∀ k : ℕ, ∀ a, c.rank d a = k → a ≠ d →
      PathAvoid G d a (c.root d) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro a hak had
        by_cases har : a = c.root d
        · subst a
          exact .nil (hc d).1
        · obtain ⟨hpd, hap, hlt⟩ := (hc d).2.2 a had har
          have hpk : c.rank d (c.parent d a) < k := by omega
          exact .cons had hpd hap (ih _ hpk _ rfl hpd)
  exact fun a ha => aux _ a rfl ha

/-- A concrete, finite decreasing-parent certificate proves actual
vertex-deletion connectivity, with paths defined independently of it. -/
theorem certificate_twoConnected {n : ℕ} {G : Graph n}
    (hn : 3 ≤ n) (hs : Simple G) {c : DeletionCertificate n}
    (hc : CertificateValid G c) : TwoConnected G := by
  refine ⟨hn, ?_⟩
  intro d a b had hbd
  exact path_append (certificate_reaches_root hc d a had)
    (path_reverse hs.2 (certificate_reaches_root hc d b hbd))

theorem shape_count (T : BinaryShape) : T.inner + 1 = T.leaves := by
  induction T with
  | leaf => rfl
  | fork a b ha hb =>
      simp only [BinaryShape.inner, BinaryShape.leaves]
      omega

/-- The obstruction quantifies over every full binary shape and every possible
assignment of graph triangles to its interior vertices, not a guessed median. -/
theorem no_cover_by_cardinality {n : ℕ} {G : Graph n}
    (hcount : (triangles G).card + 2 < n) (T : BinaryShape)
    (hsize : T.leaves + 1 = n)
    (median : {t // t ∈ triangles G} → Fin T.inner) :
    ¬ Function.Surjective median := by
  intro hsurj
  have hle := Fintype.card_le_of_surjective median hsurj
  have hle' : T.inner ≤ (triangles G).card := by simpa using hle
  have hs := shape_count T
  omega

theorem no_local_injection {n : ℕ} (F : Finset (Triple n))
    (hbad : (unionVertices F).card < F.card + 2)
    (T : BinaryShape) (hsize : T.leaves + 1 = (unionVertices F).card)
    (median : {t // t ∈ F} → Fin T.inner) :
    ¬ Function.Injective median := by
  intro hinj
  have hle := Fintype.card_le_of_injective median hinj
  have hle' : F.card ≤ T.inner := by simpa using hle
  have hs := shape_count T
  omega

theorem not_hall_of_witness {n : ℕ} {C F : Finset (Triple n)}
    (hsub : F ⊆ C) (hne : F.Nonempty)
    (hbad : (unionVertices F).card < F.card + 2) :
    ¬ HallSurplusTwo C := by
  intro hall
  have := hall F hsub hne
  omega

theorem triangle_card {n : ℕ} {G : Graph n} {t : Triple n}
    (ht : t ∈ triangles G) : (vertices t).card = 3 := by
  have hi : IsTriangle G t := (Finset.mem_filter.mp ht).2
  have hab : t.1 ≠ t.2.1 := ne_of_lt hi.1
  have hbc : t.2.1 ≠ t.2.2 := ne_of_lt hi.2.1
  have hac : t.1 ≠ t.2.2 := ne_of_lt (lt_trans hi.1 hi.2.1)
  simp [vertices, hab, hbc, hac]

/-- The two-unit Hall surplus is equivalent to ordinary Hall inequalities
after deleting each pair of vertices. This is the finite condition checked
by the reference matching implementation. -/
theorem hall_iff_pair_deleted {n : ℕ} {G : Graph n}
    {C : Finset (Triple n)} (hC : C ⊆ triangles G) :
    HallSurplusTwo C ↔ PairDeletedHall C := by
  constructor
  · intro hall a b hab F hF
    by_cases hne : F.Nonempty
    · have hlow := hall F hF hne
      have hupper := Finset.card_le_card_sdiff_add_card
        (s := unionVertices F) (t := {a, b})
      have hpair : ({a, b} : Finset (V n)).card = 2 := by simp [hab]
      rw [hpair] at hupper
      omega
    · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst F
      simp
  · intro deleted F hF hne
    obtain ⟨t, ht⟩ := hne
    have htC : t ∈ triangles G := hC (hF ht)
    have hin : vertices t ⊆ unionVertices F := by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨t, ht, ha⟩
    have hc3 := triangle_card htC
    have hc : 3 ≤ (unionVertices F).card := by
      have := Finset.card_le_card hin
      omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (show 1 < (unionVertices F).card by omega)
    have hpairsub : ({a, b} : Finset (V n)) ⊆ unionVertices F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have heq := Finset.card_sdiff_add_card_eq_card hpairsub
    have hpair : ({a, b} : Finset (V n)).card = 2 := by simp [hab]
    rw [hpair] at heq
    have hle := deleted a b hab F hF
    omega

/-- Correct counting identity for a decomposition into 2-tree blocks:
`q` counts the block triangles with multiplicity. No global relation
`q=n-2` follows from the definition of decomposition. -/
theorem decomposition_count {m q e : ℕ} {sizes : Fin m → ℕ}
    (hsize : ∀ i, 2 ≤ sizes i)
    (hq : q = ∑ i, (sizes i - 2))
    (he : e = ∑ i, (2 * sizes i - 3)) :
    e = 2 * q + m := by
  have ht : ∀ i, 2 * sizes i - 3 = 2 * (sizes i - 2) + 1 := by
    intro i
    have := hsize i
    omega
  calc
    e = ∑ i, (2 * (sizes i - 2) + 1) := by
      rw [he]
      apply Finset.sum_congr rfl
      intro i hi
      exact ht i
    _ = 2 * (∑ i, (sizes i - 2)) + m := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * q + m := by rw [hq]

theorem necklace_count_gap (m : ℕ) (hm : 4 ≤ m) :
    m + 2 < 2 * m ∧ 3 * m ≠ 2 * (2 * m) - 4 + m := by omega

end TripletRealization
