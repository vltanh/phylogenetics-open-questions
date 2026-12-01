module

public import FixingExtremum.Girth
public import FixingExtremum.Partition
public import FixingExtremum.Restriction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! At the first order `|U| = k + 2` a family is read through its graph of complementary pairs.
A partition of `U` into `k` blocks has one block of three or two blocks of two, so a cut is a
triangle or a four-cycle of the graph. A stable family with no cut and five members is a five-cycle,
unique up to a bijection of `U`, and below the first order no nonempty family is stable without a
cut. -/

namespace FixingExtremum

open Finset

variable {α : Type*} [DecidableEq α]

/-- Three vertices pairwise joined in `E`. -/
def HasTriangle (E : Finset (Finset α)) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b} ∈ E ∧ {a, c} ∈ E ∧ {b, c} ∈ E

/-- A four-cycle `a c b d`: two disjoint pairs `{a,b}`, `{c,d}` with the four edges between them. -/
def HasFourCycle (E : Finset (Finset α)) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    {a, c} ∈ E ∧ {a, d} ∈ E ∧ {b, c} ∈ E ∧ {b, d} ∈ E

/-- The family whose graph is the five-cycle `c 0, …, c 4`: the complements of its edges. -/
def cycleFamily (U : Finset α) (c : Fin 5 → α) : Finset (Finset α) :=
  Finset.univ.image (fun i : Fin 5 => U \ {c i, c (i + 1)})

/-! ### Complementary pairs -/

theorem mem_complementEdges {k : ℕ} {U : Finset α} {D : Finset (Finset α)} (un : Uniform k U D)
    {e : Finset α} : e ∈ complementEdges U D ↔ e ⊆ U ∧ U \ e ∈ D := by
  constructor
  · intro h
    obtain ⟨F, hF, rfl⟩ := mem_image.mp h
    exact ⟨sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self (un F hF).1]⟩
  · rintro ⟨sub, h⟩
    exact mem_image.mpr ⟨_, h, Finset.sdiff_sdiff_eq_self sub⟩

theorem image_complementEdges {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) : (complementEdges U D).image (U \ ·) = D := by
  ext F
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact ((mem_complementEdges un).mp he).2
  · intro hF
    exact mem_image.mpr
      ⟨U \ F, mem_image_of_mem _ hF, Finset.sdiff_sdiff_eq_self (un F hF).1⟩

theorem card_complementEdges {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) : (complementEdges U D).card = D.card := by
  apply card_image_of_injOn
  intro F hF G hG eq
  have back := congrArg (U \ ·) eq
  simpa only [Finset.sdiff_sdiff_eq_self (un F hF).1, Finset.sdiff_sdiff_eq_self (un G hG).1]
    using back

/-- Two uniform families with the same graph are equal. -/
theorem eq_of_complementEdges_eq {k : ℕ} {U : Finset α} {D D' : Finset (Finset α)}
    (un : Uniform k U D) (un' : Uniform k U D') (h : complementEdges U D = complementEdges U D') :
    D = D' := by
  rw [← image_complementEdges un, h, image_complementEdges un']

/-! ### Partitions made of a few blocks and singletons -/

/-- The partition of `S` into singletons. -/
def singletonBlocks (S : Finset α) : Finset (Finset α) := S.image (fun x => ({x} : Finset α))

theorem singletonBlocks_partition (S : Finset α) : IsPartition S.card S (singletonBlocks S) := by
  refine ⟨card_image_of_injective _ singleton_injective, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨x, -, rfl⟩ := mem_image.mp hB
    exact singleton_nonempty x
  · intro B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
    exact singleton_subset_iff.mpr hx
  · intro B hB C hC ne
    obtain ⟨x, -, rfl⟩ := mem_image.mp hB
    obtain ⟨y, -, rfl⟩ := mem_image.mp hC
    exact disjoint_singleton.mpr (fun h => ne (by rw [h]))
  · intro x hx
    exact ⟨{x}, mem_image_of_mem _ hx, mem_singleton_self x⟩

/-- The only transversal of the singletons of `S` is `S`. -/
theorem transversal_singletonBlocks {S F : Finset α} :
    Transversal (singletonBlocks S) F ↔ F = S := by
  constructor
  · rintro ⟨one, cover⟩
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, xB⟩ := cover x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
      rwa [mem_singleton.mp xB]
    · intro hx
      have h := one {x} (mem_image_of_mem _ hx)
      by_contra hn
      simp [inter_singleton_of_notMem hn] at h
  · rintro rfl
    refine ⟨fun B hB => ?_, fun x hx => ⟨{x}, mem_image_of_mem _ hx, mem_singleton_self x⟩⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    rw [inter_singleton_of_mem hy, card_singleton]

theorem partition_insert_sep {m : ℕ} {U A : Finset α} {P : Finset (Finset α)}
    (part : IsPartition m (U \ A) P) : ∀ B ∈ P, Disjoint A B :=
  fun B hB => disjoint_of_subset_right (part.2.2.1 B hB) disjoint_sdiff

/-- A nonempty block `A ⊆ U` beside a partition of `U \ A` is a partition of `U`. -/
theorem partition_insert {m : ℕ} {U A : Finset α} {P : Finset (Finset α)}
    (part : IsPartition m (U \ A) P) (au : A ⊆ U) (an : A.Nonempty) :
    IsPartition (m + 1) U (insert A P) := by
  have sep := partition_insert_sep part
  obtain ⟨pc, ne, sub, pw, cov⟩ := part
  have notMem : A ∉ P := fun h => by
    obtain ⟨x, hx⟩ := an
    exact disjoint_left.mp (sep A h) hx hx
  refine ⟨by rw [card_insert_of_notMem notMem, pc], ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact an
    · exact ne B hB
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact au
    · exact (sub B hB).trans sdiff_subset
  · intro B hB C hC bc
    rcases mem_insert.mp hB with eB | eB <;> rcases mem_insert.mp hC with eC | eC
    · exact absurd (eB.trans eC.symm) bc
    · rw [eB]
      exact sep C eC
    · rw [eC]
      exact (sep B eB).symm
    · exact pw B eB C eC bc
  · intro x hx
    by_cases h : x ∈ A
    · exact ⟨A, mem_insert_self _ _, h⟩
    · obtain ⟨B, hB, xB⟩ := cov x (mem_sdiff.mpr ⟨hx, h⟩)
      exact ⟨B, mem_insert_of_mem hB, xB⟩

/-- The transversals of a block `A` beside the singletons of `U \ A`: one element of `A` and all
of `U \ A`. -/
theorem transversal_block_singletons {U A F : Finset α} :
    Transversal (insert A (singletonBlocks (U \ A))) F ↔ ∃ x ∈ A, F = insert x (U \ A) := by
  rw [transversal_cons (partition_insert_sep (singletonBlocks_partition (U \ A)))]
  simp only [mem_sections, transversal_singletonBlocks, exists_eq_left]

theorem insert_sdiff_insert {U R : Finset α} {x : α} (hx : x ∈ U) (xr : x ∉ R) :
    insert x (U \ insert x R) = U \ R := by
  ext y
  by_cases h : y = x
  · subst h
    simp [hx, xr]
  · simp [h]

theorem insert_insert_sdiff_pairs {U : Finset α} {x x' y y' : α} (hx : x ∈ U) (hy : y ∈ U)
    (xx' : x ≠ x') (xy : x ≠ y) (xy' : x ≠ y') (yx' : y ≠ x') (yy' : y ≠ y') :
    insert x (insert y ((U \ {x, x'}) \ {y, y'})) = U \ {x', y'} := by
  ext z
  by_cases h : z = x
  · subst h
    simp [hx, xx', xy']
  by_cases h' : z = y
  · subst h'
    simp [hy, yx', yy']
  simp [h, h', and_assoc]

/-- The complement `U \ R` is a transversal of a partition of `U` when every block has exactly
one element outside `R`. -/
theorem transversal_sdiff {k : ℕ} {U R : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) (one : ∀ B ∈ P, (B \ R).card = 1) : Transversal P (U \ R) := by
  refine ⟨fun B hB => ?_, fun x hx => part.2.2.2.2 x (mem_sdiff.mp hx).1⟩
  have : (U \ R) ∩ B = B \ R := by
    ext x
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨_, h⟩, hb⟩
      exact ⟨hb, h⟩
    · rintro ⟨hb, h⟩
      exact ⟨⟨part.2.2.1 B hB hb, h⟩, hb⟩
  rw [this]
  exact one B hB

theorem card_sdiff_pair {B : Finset α} {x y : α} (hB : B.card = 2) (hx : x ∈ B) (hy : y ∉ B) :
    (B \ {x, y}).card = 1 := by
  have : B \ {x, y} = B.erase x := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ⟨zb, h⟩
      exact ⟨fun e => h (Or.inl e), zb⟩
    · rintro ⟨zx, zb⟩
      exact ⟨zb, fun h => h.elim zx (fun e => hy (e ▸ zb))⟩
  rw [this, card_erase_of_mem hx, hB]

/-! ### Theorem 3.1, the cycle part -/

/-- A partition of a `(k+2)`-set into `k` nonempty blocks has one block of three elements or two
blocks of two, and all its other blocks are singletons: the block sizes exceed one by two in
total. -/
theorem partition_shapes {k : ℕ} {U : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) (size : U.card = k + 2) :
    (∃ A ∈ P, A.card = 3 ∧ ∀ B ∈ P, B ≠ A → B.card = 1) ∨
    (∃ A ∈ P, ∃ C ∈ P, A ≠ C ∧ A.card = 2 ∧ C.card = 2 ∧
      ∀ B ∈ P, B ≠ A → B ≠ C → B.card = 1) := by
  have sum := partition_card_sum part
  have ex := sum_card_eq_parts_add_excess P part.2.1
  rw [part.1] at ex
  have two : ∑ B ∈ P, (B.card - 1) = 2 := by omega
  have pos : ∀ B ∈ P, 0 < B.card := fun B h => card_pos.mpr (part.2.1 B h)
  have one_of_zero : ∀ B ∈ P, B.card - 1 = 0 → B.card = 1 := fun B h e => by
    have := pos B h
    omega
  obtain ⟨A, hA, hAe⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ B ∈ P, (B.card - 1) ≠ 0)
  have splitA := add_sum_erase P (fun B => B.card - 1) hA
  by_cases h3 : A.card - 1 = 2
  · left
    refine ⟨A, hA, by omega, fun B hB ne => ?_⟩
    have zero : ∑ B ∈ P.erase A, (B.card - 1) = 0 := by omega
    exact one_of_zero B hB ((sum_eq_zero_iff.mp zero) B (mem_erase.mpr ⟨ne, hB⟩))
  · right
    have rest : ∑ B ∈ P.erase A, (B.card - 1) ≠ 0 := by omega
    obtain ⟨C, hC, hCe⟩ := exists_ne_zero_of_sum_ne_zero rest
    have splitC := add_sum_erase (P.erase A) (fun B => B.card - 1) hC
    obtain ⟨CA, hC'⟩ := mem_erase.mp hC
    refine ⟨A, hA, C, hC', fun h => CA h.symm, by omega, by omega, fun B hB nA nC => ?_⟩
    have zero : ∑ B ∈ (P.erase A).erase C, (B.card - 1) = 0 := by omega
    exact one_of_zero B hB
      ((sum_eq_zero_iff.mp zero) B (mem_erase.mpr ⟨nC, mem_erase.mpr ⟨nA, hB⟩⟩))

/-- A cut at the first order is a triangle or a four-cycle of the graph: the complements of the
transversals of a block of three are the three pairs inside it, and those of two blocks of two
are the four pairs across them. -/
theorem triangle_or_fourCycle_of_cut {k : ℕ} {U : Finset α} {D P : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) (part : IsPartition k U P)
    (all : ∀ F, Transversal P F → F ∈ D) :
    HasTriangle (complementEdges U D) ∨ HasFourCycle (complementEdges U D) := by
  have edge : ∀ R ⊆ U, (∀ B ∈ P, (B \ R).card = 1) → R ∈ complementEdges U D :=
    fun R sub one => (mem_complementEdges un).mpr ⟨sub, all _ (transversal_sdiff part one)⟩
  have AU : ∀ A ∈ P, A ⊆ U := part.2.2.1
  rcases partition_shapes part size with ⟨A, hA, A3, rest⟩ | ⟨A, hA, C, hC, AC, A2, C2, rest⟩
  · left
    have inner : ∀ R ⊆ A, R.card = 2 → R ∈ complementEdges U D := by
      intro R sub two
      refine edge R (sub.trans (AU _ hA)) (fun B hB => ?_)
      by_cases e : B = A
      · rw [e, card_sdiff_of_subset sub, A3, two]
      · rw [sdiff_eq_self_of_disjoint (disjoint_of_subset_right sub (part.2.2.2.1 B hB _ hA e))]
        exact rest B hB e
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp A3
    refine ⟨a, b, c, ab, ac, bc, inner _ ?_ (card_pair_eq_two_iff.mpr ab),
      inner _ ?_ (card_pair_eq_two_iff.mpr ac), inner _ ?_ (card_pair_eq_two_iff.mpr bc)⟩ <;>
      simp [insert_subset_iff]
  · right
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp A2
    obtain ⟨c, d, cd, rfl⟩ := card_eq_two.mp C2
    have disj := part.2.2.2.1 _ hA _ hC AC
    have outA : ∀ x ∈ ({a, b} : Finset α), x ∉ ({c, d} : Finset α) :=
      fun x hx => disjoint_left.mp disj hx
    have outC : ∀ y ∈ ({c, d} : Finset α), y ∉ ({a, b} : Finset α) :=
      fun y hy => disjoint_right.mp disj hy
    have cross : ∀ x ∈ ({a, b} : Finset α), ∀ y ∈ ({c, d} : Finset α),
        ({x, y} : Finset α) ∈ complementEdges U D := by
      intro x hx y hy
      refine edge {x, y} (insert_subset (AU _ hA hx) (singleton_subset_iff.mpr (AU _ hC hy)))
        (fun B hB => ?_)
      by_cases eA : B = {a, b}
      · rw [eA]
        exact card_sdiff_pair A2 hx (outC y hy)
      by_cases eC : B = {c, d}
      · rw [eC, pair_comm x y]
        exact card_sdiff_pair C2 hy (outA x hx)
      rw [sdiff_eq_self_of_disjoint]
      · exact rest B hB eA eC
      · refine disjoint_insert_right.mpr ⟨fun h => ?_, disjoint_singleton_right.mpr fun h => ?_⟩
        · exact disjoint_left.mp (part.2.2.2.1 B hB _ hA eA) h hx
        · exact disjoint_left.mp (part.2.2.2.1 B hB _ hC eC) h hy
    have ne : ∀ x ∈ ({a, b} : Finset α), ∀ y ∈ ({c, d} : Finset α), x ≠ y :=
      fun x hx y hy e => outA x hx (e ▸ hy)
    refine ⟨a, b, c, d, ab, ne a ?_ c ?_, ne a ?_ d ?_, ne b ?_ c ?_, ne b ?_ d ?_, cd,
      cross a ?_ c ?_, cross a ?_ d ?_, cross b ?_ c ?_, cross b ?_ d ?_⟩ <;> simp

/-- A triangle `{a,b,c}` gives a cut: the partition into `{a,b,c}` and singletons, whose
transversals are the complements of the three pairs inside `{a,b,c}`. -/
theorem not_noCut_of_triangle {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) (tri : HasTriangle (complementEdges U D)) :
    ¬NoCut k U D := by
  obtain ⟨a, b, c, ab, ac, bc, eab, eac, ebc⟩ := tri
  have hab := (mem_complementEdges un).mp eab
  have hac := (mem_complementEdges un).mp eac
  have hbc := (mem_complementEdges un).mp ebc
  have aU : a ∈ U := hab.1 (mem_insert_self _ _)
  have bU : b ∈ U := hab.1 (by simp)
  have cU : c ∈ U := hac.1 (by simp)
  have TU : ({a, b, c} : Finset α) ⊆ U := by simp [insert_subset_iff, aU, bU, cU]
  have Tc : ({a, b, c} : Finset α).card = 3 := card_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩
  have Sc := card_sdiff_of_subset TU
  have le := card_le_card TU
  have part := partition_insert (singletonBlocks_partition (U \ {a, b, c})) TU
    ⟨a, mem_insert_self _ _⟩
  rw [show (U \ {a, b, c}).card + 1 = k by omega] at part
  intro nc
  obtain ⟨F, tr, bad⟩ := nc _ part
  obtain ⟨x, hx, rfl⟩ := transversal_block_singletons.mp tr
  apply bad
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with h | h | h <;> rw [h]
  · rw [insert_sdiff_insert aU (by simp [ab, ac])]
    exact hbc.2
  · rw [show ({a, b, c} : Finset α) = insert b {a, c} by ext; simp; tauto,
      insert_sdiff_insert bU (by simp [ab.symm, bc])]
    exact hac.2
  · rw [show ({a, b, c} : Finset α) = insert c {a, b} by ext; simp; tauto,
      insert_sdiff_insert cU (by simp [ac.symm, bc.symm])]
    exact hab.2

/-- A four-cycle `a c b d` gives a cut: the partition into `{a,b}`, `{c,d}` and singletons, whose
transversals are the complements of the four pairs across `{a,b}` and `{c,d}`. -/
theorem not_noCut_of_fourCycle {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) (four : HasFourCycle (complementEdges U D)) :
    ¬NoCut k U D := by
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, eac, ead, ebc, ebd⟩ := four
  have hac := (mem_complementEdges un).mp eac
  have had := (mem_complementEdges un).mp ead
  have hbc := (mem_complementEdges un).mp ebc
  have hbd := (mem_complementEdges un).mp ebd
  have aU : a ∈ U := hac.1 (mem_insert_self _ _)
  have bU : b ∈ U := hbc.1 (mem_insert_self _ _)
  have cU : c ∈ U := hac.1 (by simp)
  have dU : d ∈ U := had.1 (by simp)
  have AU : ({a, b} : Finset α) ⊆ U := insert_subset aU (singleton_subset_iff.mpr bU)
  have CU : ({c, d} : Finset α) ⊆ U \ {a, b} := by
    simp [insert_subset_iff, cU, dU, ac.symm, bc.symm, ad.symm, bd.symm]
  have inner := partition_insert (singletonBlocks_partition ((U \ {a, b}) \ {c, d})) CU
    ⟨c, mem_insert_self _ _⟩
  have outer := partition_insert inner AU ⟨a, mem_insert_self _ _⟩
  have c1 := card_sdiff_of_subset AU
  have c2 := card_sdiff_of_subset CU
  have l1 := card_le_card AU
  have l2 := card_le_card CU
  have pa : ({a, b} : Finset α).card = 2 := card_pair_eq_two_iff.mpr ab
  have pc : ({c, d} : Finset α).card = 2 := card_pair_eq_two_iff.mpr cd
  rw [show ((U \ {a, b}) \ {c, d}).card + 1 + 1 = k by omega] at outer
  intro nc
  obtain ⟨F, tr, bad⟩ := nc _ outer
  obtain ⟨x, hx, t, ht, rfl⟩ := (transversal_cons (partition_insert_sep inner)).mp tr
  obtain ⟨y, hy, rfl⟩ := transversal_block_singletons.mp (mem_sections.mp ht)
  apply bad
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · rw [insert_insert_sdiff_pairs aU cU ab ac ad bc.symm cd]
    exact hbd.2
  · rw [pair_comm c d, insert_insert_sdiff_pairs aU dU ab ad ac bd.symm cd.symm]
    exact hbc.2
  · rw [pair_comm a b, insert_insert_sdiff_pairs bU cU ab.symm bc bd ac.symm cd]
    exact had.2
  · rw [pair_comm a b, pair_comm c d,
      insert_insert_sdiff_pairs bU dU ab.symm bd bc ad.symm cd.symm]
    exact hac.2

/-- **Theorem 3.1** (`thm:small`), cycle part. At the first possible order, a family has no cut
exactly when the graph of complementary pairs has no triangle and no four-cycle. -/
theorem noCut_iff_no_triangle_no_fourCycle {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) :
    NoCut k U D ↔ ¬HasTriangle (complementEdges U D) ∧ ¬HasFourCycle (complementEdges U D) := by
  constructor
  · intro nc
    exact ⟨fun t => not_noCut_of_triangle un size t nc,
      fun f => not_noCut_of_fourCycle un size f nc⟩
  · rintro ⟨nt, nf⟩ P part
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (triangle_or_fourCycle_of_cut un size part h).elim nt nf

/-- **Theorem 3.1** (`thm:small`). At the first possible order, a family is stable and has no cut
exactly when the graph of complementary pairs has no vertex of degree one, no triangle and no
four-cycle. -/
theorem stable_noCut_iff {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) :
    Stable U D ∧ NoCut k U D ↔
      (∀ u ∈ U, ((complementEdges U D).filter (u ∈ ·)).card ≠ 1) ∧
        ¬HasTriangle (complementEdges U D) ∧ ¬HasFourCycle (complementEdges U D) :=
  and_congr (stable_iff_complement_degrees un size) (noCut_iff_no_triangle_no_fourCycle un size)

/-! ### The five-cycle -/

/-- The five-cycle on `Fin 5`, as a set of pairs. -/
def fiveCycle : Finset (Finset (Fin 5)) := univ.image fun i => {i, i + 1}

theorem fiveCycle_card : fiveCycle.card = 5 := by
  unfold fiveCycle
  decide

theorem fiveCycle_degree : ∀ i : Fin 5, (fiveCycle.filter (i ∈ ·)).card = 2 := by
  unfold fiveCycle
  decide

theorem fiveCycle_not_hasTriangle : ¬HasTriangle fiveCycle := by
  unfold HasTriangle fiveCycle
  decide

theorem fiveCycle_not_hasFourCycle : ¬HasFourCycle fiveCycle := by
  unfold HasFourCycle fiveCycle
  decide

theorem fin_five_ne_succ : ∀ i : Fin 5, i ≠ i + 1 := by decide

theorem image_pair {β : Type*} [DecidableEq β] (c : β → α) (i j : β) :
    ({i, j} : Finset β).image c = {c i, c j} := by
  simp [image_insert]

theorem pair_mem_image_iff {c : Fin 5 → α} (hc : Function.Injective c)
    {G : Finset (Finset (Fin 5))} {i j : Fin 5} :
    ({c i, c j} : Finset α) ∈ G.image (image c) ↔ {i, j} ∈ G := by
  rw [← image_pair c i j]
  exact (image_injective hc).mem_finset_image

theorem exists_eq_of_mem_image {c : Fin 5 → α} {G : Finset (Finset (Fin 5))} {e : Finset α}
    {x : α} (he : e ∈ G.image (image c)) (hx : x ∈ e) : ∃ i, c i = x := by
  obtain ⟨e', -, rfl⟩ := mem_image.mp he
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  exact ⟨i, rfl⟩

/-- A triangle of an injective image of a graph on `Fin 5` lies in the range. -/
theorem hasTriangle_of_image {c : Fin 5 → α} (hc : Function.Injective c)
    {G : Finset (Finset (Fin 5))} (h : HasTriangle (G.image (image c))) : HasTriangle G := by
  obtain ⟨a, b, d, ab, ad, bd, e1, e2, e3⟩ := h
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_image e1 (mem_insert_self _ _)
  obtain ⟨j, rfl⟩ := exists_eq_of_mem_image e1 (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨l, rfl⟩ := exists_eq_of_mem_image e2 (mem_insert_of_mem (mem_singleton_self _))
  exact ⟨i, j, l, fun h => ab (congrArg c h), fun h => ad (congrArg c h),
    fun h => bd (congrArg c h), (pair_mem_image_iff hc).mp e1, (pair_mem_image_iff hc).mp e2,
    (pair_mem_image_iff hc).mp e3⟩

/-- A four-cycle of an injective image of a graph on `Fin 5` lies in the range. -/
theorem hasFourCycle_of_image {c : Fin 5 → α} (hc : Function.Injective c)
    {G : Finset (Finset (Fin 5))} (h : HasFourCycle (G.image (image c))) : HasFourCycle G := by
  obtain ⟨a, b, d, e, ab, ad, ae, bd, be, de, e1, e2, e3, e4⟩ := h
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_image e1 (mem_insert_self _ _)
  obtain ⟨l, rfl⟩ := exists_eq_of_mem_image e1 (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨m, rfl⟩ := exists_eq_of_mem_image e2 (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨j, rfl⟩ := exists_eq_of_mem_image e3 (mem_insert_self _ _)
  exact ⟨i, j, l, m, fun h => ab (congrArg c h), fun h => ad (congrArg c h),
    fun h => ae (congrArg c h), fun h => bd (congrArg c h), fun h => be (congrArg c h),
    fun h => de (congrArg c h), (pair_mem_image_iff hc).mp e1, (pair_mem_image_iff hc).mp e2,
    (pair_mem_image_iff hc).mp e3, (pair_mem_image_iff hc).mp e4⟩

/-- The graph of the five-cycle family is the image of the five-cycle on `Fin 5`. -/
theorem complementEdges_cycleFamily {U : Finset α} {c : Fin 5 → α} (hc : ∀ i, c i ∈ U) :
    complementEdges U (cycleFamily U c) = fiveCycle.image (image c) := by
  unfold complementEdges cycleFamily fiveCycle
  rw [image_image, image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply, image_pair]
  exact Finset.sdiff_sdiff_eq_self
    (insert_subset (hc i) (singleton_subset_iff.mpr (hc (i + 1))))

theorem cycleFamily_uniform {k : ℕ} {U : Finset α} {c : Fin 5 → α} (inj : Function.Injective c)
    (hc : ∀ i, c i ∈ U) (size : U.card = k + 2) : Uniform k U (cycleFamily U c) := by
  intro F hF
  obtain ⟨i, -, rfl⟩ := mem_image.mp hF
  have sub : ({c i, c (i + 1)} : Finset α) ⊆ U :=
    insert_subset (hc i) (singleton_subset_iff.mpr (hc _))
  refine ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset sub, card_pair_eq_two_iff.mpr (inj.ne (fin_five_ne_succ i)), size]
  omega

theorem cycleFamily_card {k : ℕ} {U : Finset α} {c : Fin 5 → α} (inj : Function.Injective c)
    (hc : ∀ i, c i ∈ U) (size : U.card = k + 2) : (cycleFamily U c).card = 5 := by
  rw [← card_complementEdges (cycleFamily_uniform inj hc size), complementEdges_cycleFamily hc,
    card_image_of_injective _ (image_injective inj), fiveCycle_card]

/-- In the graph of the five-cycle family every vertex `c i` has degree two and every other
vertex degree zero. -/
theorem cycleFamily_degree {U : Finset α} {c : Fin 5 → α} (inj : Function.Injective c)
    (hc : ∀ i, c i ∈ U) (u : α) :
    ((complementEdges U (cycleFamily U c)).filter (u ∈ ·)).card ≠ 1 := by
  rw [complementEdges_cycleFamily hc, filter_image, card_image_of_injective _ (image_injective inj)]
  by_cases h : ∃ i, c i = u
  · obtain ⟨i, rfl⟩ := h
    have : fiveCycle.filter (fun e => c i ∈ e.image c) = fiveCycle.filter (i ∈ ·) :=
      filter_congr fun e _ => inj.mem_finset_image
    rw [this, fiveCycle_degree i]
    decide
  · have : fiveCycle.filter (fun e => u ∈ e.image c) = ∅ := by
      apply filter_false_of_mem
      intro e _ hu
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      exact h ⟨i, rfl⟩
    rw [this, card_empty]
    decide

/-- **Theorem 3.1** (`thm:small`), the five-cycle. For an injective `c : Fin 5 → U` at the first
possible order, the complements of the edges of the cycle `c 0, …, c 4` form a uniform stable
family with no cut: every vertex of the cycle has degree two, the others degree zero, and the
five-cycle has no triangle and no four-cycle. -/
theorem cycleFamily_stable_noCut {k : ℕ} {U : Finset α} {c : Fin 5 → α}
    (inj : Function.Injective c) (hc : ∀ i, c i ∈ U) (size : U.card = k + 2) :
    Uniform k U (cycleFamily U c) ∧ Stable U (cycleFamily U c) ∧
      NoCut k U (cycleFamily U c) := by
  have un := cycleFamily_uniform inj hc size
  refine ⟨un, (stable_iff_complement_degrees un size).mpr fun u _ => cycleFamily_degree inj hc u,
    ?_⟩
  rw [noCut_iff_no_triangle_no_fourCycle un size, complementEdges_cycleFamily hc]
  exact ⟨fun h => fiveCycle_not_hasTriangle (hasTriangle_of_image inj h),
    fun h => fiveCycle_not_hasFourCycle (hasFourCycle_of_image inj h)⟩

/-! ### Graphs with five edges -/

/-- The simple graph on `α` joining `x ≠ y` when `{x, y} ∈ E`. -/
def pairGraph (E : Finset (Finset α)) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => ({x, y} : Finset α) ∈ E

theorem pairGraph_adj {E : Finset (Finset α)} {x y : α} :
    (pairGraph E).Adj x y ↔ x ≠ y ∧ ({x, y} : Finset α) ∈ E := by
  rw [pairGraph, SimpleGraph.fromRel_adj, pair_comm y x, or_self]

theorem toFinset_mem_of_mem_edgeSet {E : Finset (Finset α)} {z : Sym2 α}
    (hz : z ∈ (pairGraph E).edgeSet) : z.toFinset ∈ E := by
  induction z using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet, pairGraph_adj] at hz
    rw [Sym2.toFinset_mk_eq]
    exact hz.2

theorem sym2_toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 α → Finset α) :=
  fun _ _ h => Sym2.ext fun x => by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]

instance pairGraph_finite_edgeSet (E : Finset (Finset α)) : Finite (pairGraph E).edgeSet :=
  Finite.of_injective
    (fun z : (pairGraph E).edgeSet => (⟨z.1.toFinset, toFinset_mem_of_mem_edgeSet z.2⟩ : E))
    (fun _ _ h => Subtype.ext (sym2_toFinset_injective (congrArg Subtype.val h)))

/-- The pair graph of `E` has at most `|E|` edges. -/
theorem pairGraph_ncard_edgeSet_le (E : Finset (Finset α)) :
    (pairGraph E).edgeSet.ncard ≤ E.card := by
  rw [← Set.ncard_coe_finset E]
  exact Set.ncard_le_ncard_of_injOn Sym2.toFinset (fun z hz => toFinset_mem_of_mem_edgeSet hz)
    sym2_toFinset_injective.injOn E.finite_toSet

/-- A graph with finitely many edges, an edge, and no vertex of degree one contains a cycle. Were
it acyclic, the first vertex of a longest path would have a second neighbour, which acyclicity
keeps off the path, and adding it would give a longer path. -/
theorem exists_isCycle_of_no_degree_one {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {u w : V} (h : G.Adj u w) (two : ∀ v w, G.Adj v w → ∃ w', w' ≠ w ∧ G.Adj v w') :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle := by
  have : Nonempty V := ⟨u⟩
  by_contra none
  have acyclic : G.IsAcyclic :=
    SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr fun v c hc => none ⟨v, c, hc⟩
  obtain ⟨x, y, p, hp, longest⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have nonnil : ¬p.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    have := longest u w (SimpleGraph.Walk.cons h .nil) (by simp [h.ne])
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
    omega
  obtain ⟨w', ne, adj⟩ := two x p.snd (p.adj_snd nonnil)
  by_cases on : w' ∈ p.support
  · exact ne (acyclic.eq_snd_of_adj_start hp adj on)
  · have := longest w' y (p.cons adj.symm) (hp.cons on)
    simp only [SimpleGraph.Walk.length_cons] at this
    omega

theorem pair_of_mem {e : Finset α} {v : α} (h : e.card = 2) (hv : v ∈ e) :
    ∃ w, w ≠ v ∧ e = {v, w} := by
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hv with hv | hv
  · rw [hv]
    exact ⟨y, xy.symm, rfl⟩
  · rw [mem_singleton.mp hv]
    exact ⟨x, xy, pair_comm x y⟩

/-- A graph of pairs in `U` with five edges, no vertex of degree one, no triangle and no
four-cycle is a five-cycle. It contains a cycle; the cycle has length at least five, since a
cycle of length three is a triangle and one of length four is a four-cycle; its edges are
distinct edges of the graph, of which there are five, so the cycle has length five and its five
edges are all the edges. -/
theorem eq_fiveCycle_image {U : Finset α} {E : Finset (Finset α)} (pairs : Uniform 2 U E)
    (five : E.card = 5) (deg : ∀ u ∈ U, (E.filter (u ∈ ·)).card ≠ 1) (nt : ¬HasTriangle E)
    (nf : ¬HasFourCycle E) :
    ∃ c : Fin 5 → α, Function.Injective c ∧ (∀ i, c i ∈ U) ∧ E = fiveCycle.image (image c) := by
  -- an edge, and no vertex of degree one
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (pairs _ he).2
  have two : ∀ v w, (pairGraph E).Adj v w → ∃ w', w' ≠ w ∧ (pairGraph E).Adj v w' := by
    intro v w hvw
    obtain ⟨vw, hmem⟩ := pairGraph_adj.mp hvw
    have vU : v ∈ U := (pairs _ hmem).1 (mem_insert_self _ _)
    have inFilter : ({v, w} : Finset α) ∈ E.filter (v ∈ ·) :=
      mem_filter.mpr ⟨hmem, mem_insert_self _ _⟩
    have big : 1 < (E.filter (v ∈ ·)).card := by
      have := card_pos.mpr ⟨_, inFilter⟩
      have := deg v vU
      omega
    obtain ⟨e', he', ne⟩ := exists_mem_ne big {v, w}
    obtain ⟨he'E, ve'⟩ := mem_filter.mp he'
    obtain ⟨w', w'v, rfl⟩ := pair_of_mem (pairs e' he'E).2 ve'
    exact ⟨w', fun h => ne (by rw [h]), pairGraph_adj.mpr ⟨w'v.symm, he'E⟩⟩
  -- a cycle
  obtain ⟨v, cyc, hcyc⟩ := exists_isCycle_of_no_degree_one (pairGraph_adj.mpr ⟨ab, he⟩) two
  have step : ∀ i < cyc.length, ({cyc.getVert i, cyc.getVert (i + 1)} : Finset α) ∈ E :=
    fun i hi => (pairGraph_adj.mp (cyc.adj_getVert_succ hi)).2
  have ne : ∀ i < cyc.length, ∀ j < cyc.length, i ≠ j → cyc.getVert i ≠ cyc.getVert j :=
    fun i hi j hj ij h => ij (hcyc.getVert_injOn' hi hj h)
  have last : cyc.getVert cyc.length = cyc.getVert 0 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have three := hcyc.three_le_length
  -- length three is a triangle
  have not3 : cyc.length ≠ 3 := by
    intro h3
    have e20 := step 2 (by omega)
    rw [show 2 + 1 = cyc.length by omega, last, pair_comm] at e20
    exact nt ⟨cyc.getVert 0, cyc.getVert 1, cyc.getVert 2, ne 0 (by omega) 1 (by omega) (by omega),
      ne 0 (by omega) 2 (by omega) (by omega), ne 1 (by omega) 2 (by omega) (by omega),
      step 0 (by omega), e20, step 1 (by omega)⟩
  -- length four is a four-cycle
  have not4 : cyc.length ≠ 4 := by
    intro h4
    have e30 := step 3 (by omega)
    rw [show 3 + 1 = cyc.length by omega, last, pair_comm] at e30
    have e21 := step 1 (by omega)
    rw [pair_comm] at e21
    exact nf ⟨cyc.getVert 0, cyc.getVert 2, cyc.getVert 1, cyc.getVert 3,
      ne 0 (by omega) 2 (by omega) (by omega), ne 0 (by omega) 1 (by omega) (by omega),
      ne 0 (by omega) 3 (by omega) (by omega), ne 2 (by omega) 1 (by omega) (by omega),
      ne 2 (by omega) 3 (by omega) (by omega), ne 1 (by omega) 3 (by omega) (by omega),
      step 0 (by omega), e30, e21, step 2 (by omega)⟩
  -- distinct edges of a graph with five edges
  have le5 : cyc.length ≤ 5 := by
    have := hcyc.isCircuit.isTrail.length_le_ncard_edgeSet
    have := pairGraph_ncard_edgeSet_le E
    omega
  have len : cyc.length = 5 := by omega
  -- the five-cycle on the vertices of the cycle
  let c : Fin 5 → α := fun i => cyc.getVert i
  have inj : Function.Injective c := fun i j h =>
    Fin.ext (by_contra fun ij => ne i (by omega) j (by omega) ij h)
  have cU : ∀ i, c i ∈ U := fun i => (pairs _ (step i (by omega))).1 (mem_insert_self _ _)
  have edges : ∀ i : Fin 5, ({c i, c (i + 1)} : Finset α) ∈ E := by
    intro i
    fin_cases i
    · simpa [c] using step 0 (by omega)
    · simpa [c] using step 1 (by omega)
    · simpa [c] using step 2 (by omega)
    · simpa [c] using step 3 (by omega)
    · have e40 := step 4 (by omega)
      rw [show 4 + 1 = cyc.length by omega, last] at e40
      simpa [c] using e40
  have sub : fiveCycle.image (image c) ⊆ E := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    rw [image_pair]
    exact edges i
  refine ⟨c, inj, cU, (eq_of_subset_of_card_le sub ?_).symm⟩
  rw [card_image_of_injective _ (image_injective inj), fiveCycle_card, five]

/-- **Theorem 3.1** (`thm:small`), five members. At the first possible order, the stable families
with no cut and five members are exactly the five-cycle families. -/
theorem stable_noCut_card_five_iff {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k + 2) :
    Stable U D ∧ NoCut k U D ∧ D.card = 5 ↔
      ∃ c : Fin 5 → α, Function.Injective c ∧ (∀ i, c i ∈ U) ∧ D = cycleFamily U c := by
  constructor
  · rintro ⟨st, nc, five⟩
    obtain ⟨nt, nf⟩ := (noCut_iff_no_triangle_no_fourCycle un size).mp nc
    obtain ⟨c, inj, hc, eq⟩ := eq_fiveCycle_image (complementEdges_uniform un size)
      ((card_complementEdges un).trans five) ((stable_iff_complement_degrees un size).mp st) nt nf
    refine ⟨c, inj, hc, eq_of_complementEdges_eq un (cycleFamily_uniform inj hc size) ?_⟩
    rw [eq, complementEdges_cycleFamily hc]
  · rintro ⟨c, inj, hc, rfl⟩
    obtain ⟨-, st, nc⟩ := cycleFamily_stable_noCut inj hc size
    exact ⟨st, nc, cycleFamily_card inj hc size⟩

/-! ### Uniqueness -/

/-- Two injections `Fin 5 → U` differ by a bijection of `U`. -/
theorem exists_bijOn_extend {U : Finset α} {c c' : Fin 5 → α} (inj : Function.Injective c)
    (hc : ∀ i, c i ∈ U) (inj' : Function.Injective c') (hc' : ∀ i, c' i ∈ U) :
    ∃ f : α → α, Set.BijOn f U U ∧ ∀ i, f (c i) = c' i := by
  let s : Finset U := univ.image fun i => ⟨c i, hc i⟩
  let g : U → α := fun x => c' (Function.invFun c x.1)
  have back : ∀ i, Function.invFun c (c i) = i := Function.leftInverse_invFun inj
  obtain ⟨σ, hσ⟩ := Finset.exists_equiv_extend_of_card_eq (α := U) (t := U) (s := s) (f := g)
    (Fintype.card_coe U)
    (by
      intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      exact hc' _)
    (by
      intro x hx y hy h
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      simp only [g, back] at h
      rw [inj' h])
  refine ⟨fun x => if hx : x ∈ U then (σ ⟨x, hx⟩ : α) else x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx' : x ∈ U := hx
    dsimp only
    rw [dite_eq_left hx']
    exact (σ ⟨x, hx'⟩).2
  · intro x hx y hy h
    have hx' : x ∈ U := hx
    have hy' : y ∈ U := hy
    dsimp only at h
    rw [dite_eq_left hx', dite_eq_left hy'] at h
    exact congrArg Subtype.val (σ.injective (Subtype.ext h))
  · intro y hy
    have hy' : y ∈ U := hy
    refine ⟨σ.symm ⟨y, hy'⟩, (σ.symm ⟨y, hy'⟩).2, ?_⟩
    simp
  · intro i
    dsimp only
    rw [dite_eq_left (hc i)]
    rw [hσ _ (mem_image_of_mem _ (mem_univ i))]
    simp [g, back]

/-- A bijection of `U` carries the five-cycle family of `c` to that of its composite with `c`. -/
theorem image_cycleFamily {U : Finset α} {c c' : Fin 5 → α} {f : α → α}
    (bij : Set.BijOn f U U) (fc : ∀ i, f (c i) = c' i) (hc : ∀ i, c i ∈ U) :
    (cycleFamily U c).image (image f) = cycleFamily U c' := by
  have img : U.image f = U := by
    apply coe_injective
    rw [coe_image]
    exact bij.image_eq
  unfold cycleFamily
  rw [image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply]
  rw [image_sdiff_of_injOn bij.injOn (insert_subset (hc i) (singleton_subset_iff.mpr (hc _))),
    img, image_pair, fc, fc]

/-- **Corollary 3.3** (`cor:sharp`), uniqueness. At the first possible order, two stable families
with no cut and five members differ by a bijection of `U`. -/
theorem cycleFamily_unique {k : ℕ} {U : Finset α} {D D' : Finset (Finset α)}
    (size : U.card = k + 2)
    (hD : Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧ D.card = 5)
    (hD' : Uniform k U D' ∧ Stable U D' ∧ NoCut k U D' ∧ D'.card = 5) :
    ∃ f : α → α, Set.BijOn f U U ∧ D' = D.image (Finset.image f) := by
  obtain ⟨c, inj, hc, rfl⟩ := (stable_noCut_card_five_iff hD.1 size).mp hD.2
  obtain ⟨c', inj', hc', rfl⟩ := (stable_noCut_card_five_iff hD'.1 size).mp hD'.2
  obtain ⟨f, bij, fc⟩ := exists_bijOn_extend inj hc inj' hc'
  exact ⟨f, bij, (image_cycleFamily bij fc hc).symm⟩

/-! ### Below the first order -/

/-- **Remark 3.4** (`rem:small`): no examples below `k + 2`. On at most `k + 1` elements, a stable
family of `k`-subsets with no cut is empty. On `k` elements the only possible member is `U`, the only
transversal of the singletons. On `k + 1` elements a member `U - a` and stability give a second
member `U - b`, and these are the two transversals of `{a, b}` beside the singletons. -/
theorem eq_empty_of_card_le_succ {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (st : Stable U D) (nc : NoCut k U D) (small : U.card ≤ k + 1) :
    D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨FU, Fk⟩ := un F hF
  have le := card_le_card FU
  rcases (show U.card = k ∨ U.card = k + 1 by omega) with h | h
  · have FeqU : F = U := eq_of_subset_of_card_le FU (by omega)
    have part := singletonBlocks_partition U
    rw [h] at part
    obtain ⟨G, tr, bad⟩ := nc _ part
    rw [transversal_singletonBlocks.mp tr, ← FeqU] at bad
    exact bad hF
  · have one : (U \ F).card = 1 := by
      rw [card_sdiff_of_subset FU]
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp one
    have aU : a ∈ U := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
    have aF : a ∉ F := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).2
    have Feq : F = U.erase a := by
      rw [← sdiff_singleton_eq_erase, ← ha, Finset.sdiff_sdiff_eq_self FU]
    obtain ⟨b, hb, hbD⟩ := st F hF a aU aF
    have bU : b ∈ U := FU hb
    have ba : b ≠ a := fun e => aF (e ▸ hb)
    have second : U.erase b ∈ D := by
      have : insert a (F.erase b) = U.erase b := by
        rw [Feq, erase_right_comm, insert_erase (mem_erase.mpr ⟨ba.symm, aU⟩)]
      rwa [this] at hbD
    have AU : ({a, b} : Finset α) ⊆ U := insert_subset aU (singleton_subset_iff.mpr bU)
    have part := partition_insert (singletonBlocks_partition (U \ {a, b})) AU
      ⟨a, mem_insert_self _ _⟩
    have c1 := card_sdiff_of_subset AU
    have c2 : ({a, b} : Finset α).card = 2 := card_pair_eq_two_iff.mpr ba.symm
    have l2 := card_le_card AU
    rw [show (U \ {a, b}).card + 1 = k by omega] at part
    obtain ⟨G, tr, bad⟩ := nc _ part
    obtain ⟨x, hx, rfl⟩ := transversal_block_singletons.mp tr
    apply bad
    rcases mem_insert.mp hx with hx | hx
    · rw [hx, insert_sdiff_insert aU (by simp [ba.symm]), sdiff_singleton_eq_erase]
      exact second
    · rw [mem_singleton.mp hx, pair_comm a b, insert_sdiff_insert bU (by simp [ba]),
        sdiff_singleton_eq_erase, ← Feq]
      exact hF

end FixingExtremum
