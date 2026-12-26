module

public import EQSCherry.Quotient

@[expose] public section

namespace EQSCherry
open Finset
variable {α : Type*} [DecidableEq α]

theorem collapse_image {U : Finset α} {x y : α}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    U.image (collapse x y) = U.erase y := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    by_cases eq : w=y
    · subst w; simp [collapse,hx,ne]
    · simp [collapse,eq,hw]
  · intro hz
    obtain ⟨zy,zu⟩ := mem_erase.mp hz
    exact mem_image.mpr ⟨z,zu,by simp [collapse,zy]⟩

theorem cherry_side_fibers {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (ch : Cherry S x y) : SideFibers U (collapse x y) S := by
  intro z hz
  rw [collapse_image hx hy ch.1] at hz
  obtain ⟨zy,zu⟩ := mem_erase.mp hz
  by_cases zx : z=x
  · subst z
    have eq : pull U (collapse x y) {x} = {x,y} := by
      ext w
      by_cases wy : w=y
      · subst w; simp [collapse,hy]
      · simp only [mem_pull,mem_singleton,mem_insert,collapse,if_neg wy]
        constructor
        · rintro ⟨_,eq⟩; exact Or.inl eq
        · rintro (eq|eq)
          · subst w; exact ⟨hx,rfl⟩
          · exact (wy eq).elim
    exact eq.symm ▸ ch.2
  · have eq : pull U (collapse x y) {z} = {z} := by
      ext w
      by_cases wy : w=y
      · subst w; simp [collapse,Ne.symm zx,Ne.symm zy]
      · simp only [mem_pull,mem_singleton,collapse,if_neg wy]
        exact ⟨fun h => h.2,fun eq => ⟨eq.symm ▸ zu,eq⟩⟩
    exact eq.symm ▸ hS.singleton z zu

private theorem equal_on_pair_saturated {U A : Finset α} {x y : α}
    (bound : A ⊆ U) (hx : x ∈ U) (hy : y ∈ U)
    (agree : x ∈ A ↔ y ∈ A) :
    pull U (collapse x y) (A.image (collapse x y)) = A := by
  ext z
  constructor
  · intro hz
    obtain ⟨zu,img⟩ := mem_pull.mp hz
    obtain ⟨w,wa,eq⟩ := mem_image.mp img
    by_cases wy : w=y <;> by_cases zy : z=y
    · subst w; subst z; exact wa
    · subst w
      have zx : z=x := by simpa [collapse,zy] using eq.symm
      subst z; exact agree.mpr wa
    · subst z
      have wx : w=x := by simpa [collapse,wy] using eq
      subst w; exact agree.mp wa
    · have wz : w=z := by simpa [collapse,wy,zy] using eq
      exact wz ▸ wa
  · intro za
    exact mem_pull.mpr ⟨bound za,mem_image_of_mem _ za⟩

private theorem side_splits_pair {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {A : Finset α} (aS : A ∈ S) {x y : α}
    (pair : {x,y} ∈ S) (xa : x ∈ A) (ya : y ∉ A) :
    A={x} ∨ A=U \ {y} := by
  rcases hS.compatible A aS {x,y} pair with dis|sub|sub|un
  · exact (disjoint_left.mp dis xa (by simp)).elim
  · left
    ext z
    simp only [mem_singleton]
    constructor
    · intro za
      have := sub za
      simp only [mem_insert,mem_singleton] at this
      exact this.resolve_right (fun eq => ya (eq ▸ za))
    · rintro rfl; exact xa
  · exact (ya (sub (by simp))).elim
  · right
    ext z
    simp only [mem_sdiff,mem_singleton]
    constructor
    · intro za
      exact ⟨hS.bounded _ aS za,fun eq => ya (eq ▸ za)⟩
    · rintro ⟨zu,zy⟩
      have zz : z ∈ A ∪ {x,y} := un.symm ▸ zu
      rcases mem_union.mp zz with za|p
      · exact za
      · simp only [mem_insert,mem_singleton] at p
        rcases p with rfl|eq
        · exact xa
        · exact (zy eq).elim

/-- The quotient and the selected cherry determine every original split. -/
theorem expand_quotient {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (ch : Cherry S x y) :
    expandSides U x y (quotientSides U (collapse x y) S) = S := by
  classical
  ext A
  constructor
  · intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp hm
      exact (mem_quotientSides.mp hB).2
    · simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · exact hS.singleton x hx
      · exact hS.singleton y hy
      · exact hS.complement _ (hS.singleton x hx)
      · exact hS.complement _ (hS.singleton y hy)
  · intro aS
    by_cases agree : x ∈ A ↔ y ∈ A
    · apply mem_union_left
      let f := collapse x y
      have sat : pull U f (A.image f) = A := equal_on_pair_saturated (hS.bounded _ aS) hx hy agree
      exact mem_image.mpr ⟨A.image f,mem_quotientSides.mpr
        ⟨image_subset_image (hS.bounded _ aS),sat.symm ▸ aS⟩,sat⟩
    · apply mem_union_right
      by_cases xa : x ∈ A
      · have ya : y ∉ A := by intro ya; exact agree (iff_of_true xa ya)
        rcases side_splits_pair hS aS ch.2 xa ya with eq|eq <;> simp [eq]
      · have ya : y ∈ A := by by_contra ny; exact agree (iff_of_false xa ny)
        have pair : {y,x} ∈ S := by simpa [pair_comm] using ch.2
        rcases side_splits_pair hS aS pair ya xa with eq|eq <;> simp [eq]

/-- The three-leaf unrooted binary tree has only its trivial splits. -/
theorem three_taxon_sides {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : U.card=3) : S=trivialSides U := by
  ext A
  constructor
  · intro aS
    have b : A ⊆ U := hS.bounded _ aS
    have na := (hS.nonempty _ aS).card_pos
    have nc := (hS.nonempty _ (hS.complement _ aS)).card_pos
    have total := card_sdiff_add_card_eq_card b
    have cases : A.card=1 ∨ (U \ A).card=1 := by omega
    rcases cases with h|h
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      exact mem_union_left _ (mem_image.mpr ⟨x,b (mem_singleton_self x),rfl⟩)
    · obtain ⟨x,eq⟩ := card_eq_one.mp h
      have xu : x ∈ U := sdiff_subset (eq.symm ▸ mem_singleton_self x)
      have aeq : U \ {x}=A := by rw [← eq, Finset.sdiff_sdiff_eq_self b]
      exact mem_union_right _ (mem_image.mpr ⟨x,xu,aeq⟩)
  · intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact hS.singleton x hx
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact hS.complement _ (hS.singleton x hx)

/-- Every zero-good reduction order reconstructs the full input tree's split set. -/
theorem decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : Decodes U Q R) : R=S := by
  induction run generalizing S with
  | stop U Q hn => exact (three_taxon_sides hS hn).symm
  | @step U Q R x y large hx hy ne zero tail ih =>
    have ch := (zeroGood_iff_cherry hS large hQ hx hy ne).mp zero
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hq := quotient_pathCover hS (collapse x y) fib hQ
    rw [collapse_image hx hy ne] at hs hq
    have eq := ih hs hq
    rw [eq]
    exact expand_quotient hS hx hy ch

/-- On every path-covering system, the algorithm always finds another cherry
until exactly three active taxa remain. -/
theorem decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : ∃ R, Decodes U Q R := by
  induction hncard : U.card using Nat.strong_induction_on generalizing U S Q with
  | ind n ih =>
    by_cases three : U.card=3
    · exact ⟨_,.stop U Q three⟩
    have large : 4 ≤ U.card := by omega
    obtain ⟨x,hx,y,hy,ch⟩ := cherry_exists hS hn
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hq := quotient_pathCover hS (collapse x y) fib hQ
    rw [collapse_image hx hy ch.1] at hs hq
    have size : (U.erase y).card+1=U.card := card_erase_add_one hy
    obtain ⟨R,run⟩ := ih (U.erase y).card (by omega) hs (by omega) hq rfl
    exact ⟨_,.step large hx hy ch.1 ((zeroGood_iff_cherry hS large hQ hx hy ch.1).mpr ch) run⟩

/-- The reconstruction theorem, with no fixed bound on the number of taxa. -/
theorem reconstruct_pathCover {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : Decodes U Q S ∧ ∀ R, Decodes U Q R → R=S := by
  obtain ⟨R,run⟩ := decoder_exists hS hn hQ
  have eq := decoder_correct hS hQ run
  exact ⟨eq ▸ run,fun R h => decoder_correct hS hQ h⟩

end EQSCherry
