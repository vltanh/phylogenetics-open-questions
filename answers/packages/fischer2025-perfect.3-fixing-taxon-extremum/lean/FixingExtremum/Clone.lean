module

public import FixingExtremum.Girth
public import FixingExtremum.Partition

@[expose] public section

/-! # Cloning an element (Lemma 3.2)

Cloning `w ∈ U` into a new element `z` keeps every member of `D` and adds, for each member `F` that
contains `w`, the set `F - w + z`, obtained from `F` by exchanging `w` and `z`. The new family is
invariant under this exchange, and none of its members contains both `w` and `z`. -/
namespace FixingExtremum

open Finset
variable {α : Type*} [DecidableEq α]

/-- The family of Lemma 3.2: the members of `D`, and for each member `F` that contains `w` the set
obtained from `F` by replacing `w` with `z`. -/
def cloneFamily (D : Finset (Finset α)) (w z : α) : Finset (Finset α) :=
  D ∪ (D.filter (w ∈ ·)).image (fun F => F.image (Equiv.swap w z))

section

variable {k : ℕ} {U : Finset α} {D : Finset (Finset α)} {w z : α}

private theorem swap_swap_image (F : Finset α) :
    (F.image (Equiv.swap w z)).image (Equiv.swap w z) = F := by
  simp [Finset.image_image, Function.comp_def, Equiv.swap_apply_self]

private theorem swap_mem_swap_image {F : Finset α} {x : α} :
    Equiv.swap w z x ∈ F.image (Equiv.swap w z) ↔ x ∈ F :=
  (Equiv.swap w z).injective.mem_finset_image

/-- `z ∈ F - w + z` exactly when `w ∈ F`. -/
private theorem z_mem_swap_image {F : Finset α} : z ∈ F.image (Equiv.swap w z) ↔ w ∈ F := by
  have h := swap_mem_swap_image (w := w) (z := z) (F := F) (x := w)
  rwa [Equiv.swap_apply_left] at h

private theorem w_mem_swap_image {F : Finset α} : w ∈ F.image (Equiv.swap w z) ↔ z ∈ F := by
  have h := swap_mem_swap_image (w := w) (z := z) (F := F) (x := z)
  rwa [Equiv.swap_apply_right] at h

private theorem swap_image_fixed {F : Finset α} (hw : w ∉ F) (hz : z ∉ F) :
    F.image (Equiv.swap w z) = F := by
  conv_rhs => rw [← Finset.image_id (s := F)]
  apply Finset.image_congr
  intro x hx
  have hx' : x ∈ F := hx
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hw hx') (by rintro rfl; exact hz hx')

private theorem swap_image_injective :
    Function.Injective (fun F : Finset α => F.image (Equiv.swap w z)) := fun F G h =>
  (swap_swap_image F).symm.trans ((congrArg (·.image (Equiv.swap w z)) h).trans (swap_swap_image G))

/-- The new family is invariant under the exchange of `w` and `z`. -/
theorem clone_swap_mem (fresh : ∀ F ∈ D, z ∉ F) {F : Finset α} (hF : F ∈ cloneFamily D w z) :
    F.image (Equiv.swap w z) ∈ cloneFamily D w z := by
  rcases mem_union.mp hF with hd | hc
  · by_cases hw : w ∈ F
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hd, hw⟩))
    · rw [swap_image_fixed hw (fresh F hd)]
      exact hF
  · obtain ⟨G, hG, rfl⟩ := mem_image.mp hc
    rw [swap_swap_image]
    exact mem_union_left _ (mem_filter.mp hG).1

/-- No member of the new family contains both `w` and `z`. -/
theorem clone_not_both (fresh : ∀ F ∈ D, z ∉ F) {F : Finset α} (hF : F ∈ cloneFamily D w z) :
    ¬(w ∈ F ∧ z ∈ F) := by
  rcases mem_union.mp hF with hd | hc
  · exact fun h => fresh F hd h.2
  · obtain ⟨G, hG, rfl⟩ := mem_image.mp hc
    rintro ⟨h, -⟩
    exact fresh G (mem_filter.mp hG).1 (w_mem_swap_image.mp h)

/-- A member of the new family that does not contain `z` is a member of `D`. -/
theorem clone_mem_of_notMem {F : Finset α}
    (hF : F ∈ cloneFamily D w z) (hz : z ∉ F) : F ∈ D := by
  rcases mem_union.mp hF with hd | hc
  · exact hd
  · obtain ⟨G, hG, rfl⟩ := mem_image.mp hc
    exact absurd (z_mem_swap_image.mpr (mem_filter.mp hG).2) hz

theorem clone_uniform (un : Uniform k U D) (hw : w ∈ U) (hz : z ∉ U) :
    Uniform k (insert z U) (cloneFamily D w z) := by
  intro F hF
  rcases mem_union.mp hF with hd | hc
  · exact ⟨(un F hd).1.trans (subset_insert _ _), (un F hd).2⟩
  · obtain ⟨G, hG, rfl⟩ := mem_image.mp hc
    obtain ⟨sub, size⟩ := un G (mem_filter.mp hG).1
    refine ⟨fun x hx => ?_, (card_image_of_injective _ (Equiv.swap w z).injective).trans size⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    by_cases yw : y = w
    · subst yw
      simp [Equiv.swap_apply_left]
    · have yz : y ≠ z := fun e => hz (e ▸ sub hy)
      rw [Equiv.swap_apply_of_ne_of_ne yw yz]
      exact mem_insert_of_mem (sub hy)

/-- **Lemma 3.2** (`lem:clone`), stability, by the test on `(k+1)`-sets. A test set without `z` has
the same members as for `D`; one with `z` and without `w` corresponds, by the exchange of `w` and
`z`, to a test set of `D`; in one with both, the possible members are the two sets that omit one of
`w` and `z`, which the exchange interchanges, so they are in the family together or not at all. -/
theorem clone_stable (un : Uniform k U D) (st : Stable U D) (hw : w ∈ U) (hz : z ∉ U) :
    Stable (insert z U) (cloneFamily D w z) := by
  have fresh : ∀ F ∈ D, z ∉ F := fun F hF h => hz ((un F hF).1 h)
  have wz : w ≠ z := fun h => hz (h ▸ hw)
  have cun := clone_uniform un hw hz
  have test := (stable_iff_simplex_counts un).mp st
  rw [stable_iff_simplex_counts cun]
  intro S sub card
  have avoid (T : Finset α) (hT : z ∉ T) :
      (cloneFamily D w z).filter (· ⊆ T) = D.filter (· ⊆ T) := by
    ext F
    simp only [mem_filter]
    constructor
    · rintro ⟨hF, sT⟩
      exact ⟨clone_mem_of_notMem hF (fun h => hT (sT h)), sT⟩
    · rintro ⟨hF, sT⟩
      exact ⟨mem_union_left _ hF, sT⟩
  by_cases zS : z ∈ S
  · by_cases wS : w ∈ S
    · intro one
      obtain ⟨G, hG⟩ := card_eq_one.mp one
      obtain ⟨gC, gS⟩ := mem_filter.mp (hG ▸ mem_singleton_self G)
      have sgS : G.image (Equiv.swap w z) ⊆ S := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        by_cases yw : y = w
        · subst yw
          simpa [Equiv.swap_apply_left] using zS
        by_cases yz : y = z
        · subst yz
          simpa [Equiv.swap_apply_right] using wS
        rw [Equiv.swap_apply_of_ne_of_ne yw yz]
        exact gS hy
      have same : G.image (Equiv.swap w z) = G :=
        mem_singleton.mp (hG ▸ mem_filter.mpr ⟨clone_swap_mem fresh gC, sgS⟩)
      have nb := clone_not_both fresh gC
      have wG : w ∉ G := fun h => nb ⟨h, same ▸ z_mem_swap_image.mpr h⟩
      have zG : z ∉ G := fun h => nb ⟨same ▸ w_mem_swap_image.mpr h, h⟩
      have small : G ⊆ (S.erase w).erase z := fun x hx =>
        mem_erase.mpr ⟨fun e => zG (e ▸ hx), mem_erase.mpr ⟨fun e => wG (e ▸ hx), gS hx⟩⟩
      have zw : z ∈ S.erase w := mem_erase.mpr ⟨Ne.symm wz, zS⟩
      have le := card_le_card small
      have c1 := card_erase_of_mem zw
      have c2 := card_erase_of_mem wS
      have pos := card_pos.mpr ⟨z, zw⟩
      have gk := (cun G gC).2
      omega
    · let T := S.image (Equiv.swap w z)
      have zT : z ∉ T := by
        intro h
        apply wS
        exact (z_mem_swap_image (w := w) (z := z)).mp h
      have tU : T ⊆ U := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        by_cases yz : y = z
        · subst yz
          simpa [Equiv.swap_apply_right] using hw
        have yw : y ≠ w := fun e => wS (e ▸ hy)
        rw [Equiv.swap_apply_of_ne_of_ne yw yz]
        exact (mem_insert.mp (sub hy)).resolve_left yz
      have tc : T.card = k + 1 := (card_image_of_injective _ (Equiv.swap w z).injective).trans card
      have eq : ((cloneFamily D w z).filter (· ⊆ S)).card =
          ((cloneFamily D w z).filter (· ⊆ T)).card := by
        apply card_nbij' (fun F => F.image (Equiv.swap w z)) (fun F => F.image (Equiv.swap w z))
        · intro F hF
          obtain ⟨fC, fS⟩ := mem_filter.mp hF
          exact mem_filter.mpr ⟨clone_swap_mem fresh fC, image_subset_image fS⟩
        · intro F hF
          obtain ⟨fC, fT⟩ := mem_filter.mp hF
          refine mem_filter.mpr ⟨clone_swap_mem fresh fC, ?_⟩
          have h := image_subset_image (f := Equiv.swap w z) fT
          rwa [show T.image (Equiv.swap w z) = S from swap_swap_image S] at h
        · intro F _
          exact swap_swap_image F
        · intro F _
          exact swap_swap_image F
      rw [eq, avoid T zT]
      exact test T tU tc
  · rw [avoid S zS]
    exact test S (fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun e => zS (e ▸ hx))) card

/-- Deleting `z` from its block, when the block has another element, gives a partition of `U`. -/
theorem partition_delete {P : Finset (Finset α)} {B : Finset α} (part : IsPartition k (insert z U) P)
    (hz : z ∉ U) (hB : B ∈ P) (zB : z ∈ B) (ne : B ≠ {z}) :
    IsPartition k U (insert (B.erase z) (P.erase B)) := by
  obtain ⟨pk, nonempty, subset, pairwise, cover⟩ := part
  have rest : (B.erase z).Nonempty := by
    by_contra h
    apply ne
    ext x
    simp only [mem_singleton]
    refine ⟨fun hx => by_contra fun xz => h ⟨x, mem_erase.mpr ⟨xz, hx⟩⟩, fun e => e ▸ zB⟩
  have other (X : Finset α) (hX : X ∈ P.erase B) : Disjoint B X :=
    pairwise B hB X (mem_of_mem_erase hX) (mem_erase.mp hX).1.symm
  have new : B.erase z ∉ P.erase B := by
    intro h
    obtain ⟨y, hy⟩ := rest
    exact disjoint_left.mp (other _ h) (mem_of_mem_erase hy) hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem new]
    exact (card_erase_add_one hB).trans pk
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact rest
    · exact nonempty X (mem_of_mem_erase hX)
  · intro X hX x hx
    rcases mem_insert.mp hX with rfl | hX
    · obtain ⟨xz, xB⟩ := mem_erase.mp hx
      exact (mem_insert.mp (subset B hB xB)).resolve_left xz
    · have xz : x ≠ z := fun e => disjoint_left.mp (other X hX) (e ▸ zB) hx
      exact (mem_insert.mp (subset X (mem_of_mem_erase hX) hx)).resolve_left xz
  · intro X hX Y hY xy
    rcases mem_insert.mp hX with rfl | hX <;> rcases mem_insert.mp hY with rfl | hY
    · exact absurd rfl xy
    · exact disjoint_of_subset_left (erase_subset _ _) (other Y hY)
    · exact (disjoint_of_subset_left (erase_subset _ _) (other X hX)).symm
    · exact pairwise X (mem_of_mem_erase hX) Y (mem_of_mem_erase hY) xy
  · intro x hx
    obtain ⟨X, hX, xX⟩ := cover x (mem_insert_of_mem hx)
    by_cases e : X = B
    · subst e
      exact ⟨_, mem_insert_self _ _, mem_erase.mpr ⟨fun h => hz (h ▸ hx), xX⟩⟩
    · exact ⟨X, mem_insert_of_mem (mem_erase.mpr ⟨e, hX⟩), xX⟩

theorem transversal_of_delete {P : Finset (Finset α)} {B F : Finset α} (hB : B ∈ P)
    (tr : Transversal (insert (B.erase z) (P.erase B)) F) (zF : z ∉ F) : Transversal P F := by
  refine ⟨fun X hX => ?_, fun x hx => ?_⟩
  · by_cases e : X = B
    · subst e
      have eq : F ∩ X = F ∩ X.erase z := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun h => ⟨h.1, fun e => zF (e ▸ h.1), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [eq]
      exact tr.1 _ (mem_insert_self _ _)
    · exact tr.1 X (mem_insert_of_mem (mem_erase.mpr ⟨e, hX⟩))
  · obtain ⟨X, hX, xX⟩ := tr.2 x hx
    rcases mem_insert.mp hX with rfl | hX
    · exact ⟨B, hB, mem_of_mem_erase xX⟩
    · exact ⟨X, mem_of_mem_erase hX, xX⟩

/-- **Lemma 3.2** (`lem:clone`), no cut. For a partition of `U + z` into `k` blocks, delete `z`. If
every block survives, a transversal outside `D` of the partition of `U` is a transversal outside
the new family. If `{z}` is a block, a transversal containing both `z` and `w` is outside it. -/
theorem clone_noCut (un : Uniform k U D) (nc : NoCut k U D) (hw : w ∈ U) (hz : z ∉ U) :
    NoCut k (insert z U) (cloneFamily D w z) := by
  have fresh : ∀ F ∈ D, z ∉ F := fun F hF h => hz ((un F hF).1 h)
  have wz : w ≠ z := fun h => hz (h ▸ hw)
  intro P part
  obtain ⟨B, hB, zB⟩ := part.2.2.2.2 z (mem_insert_self _ _)
  by_cases single : B = {z}
  · obtain ⟨C, hC, wC⟩ := part.2.2.2.2 w (mem_insert_of_mem hw)
    have CB : C ≠ B := fun e => wz (mem_singleton.mp (single ▸ e ▸ wC))
    let Q := (P.erase B).erase C
    have inP {X : Finset α} (hX : X ∈ Q) : X ∈ P := mem_of_mem_erase (mem_of_mem_erase hX)
    have pw : PairwiseBlocks Q := fun X hX Y hY => part.2.2.2.1 X (inP hX) Y (inP hY)
    obtain ⟨t, ht⟩ : (sections Q).Nonempty := card_pos.mp (by
      rw [card_sections Q pw]
      exact prod_pos fun X hX => card_pos.mpr (part.2.1 X (inP hX)))
    have sepC : ∀ X ∈ Q, Disjoint C X := fun X hX =>
      part.2.2.2.1 C hC X (inP hX) (mem_erase.mp hX).1.symm
    have trC := (transversal_cons sepC).2 ⟨w, wC, t, ht, rfl⟩
    rw [insert_erase (mem_erase.mpr ⟨CB, hC⟩)] at trC
    have sepB : ∀ X ∈ P.erase B, Disjoint B X := fun X hX =>
      part.2.2.2.1 B hB X (mem_of_mem_erase hX) (mem_erase.mp hX).1.symm
    have trB := (transversal_cons sepB).2 ⟨z, zB, insert w t, mem_sections.mpr trC, rfl⟩
    rw [insert_erase hB] at trB
    exact ⟨_, trB, fun h =>
      clone_not_both fresh h ⟨mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩⟩
  · obtain ⟨F, tr, out⟩ := nc _ (partition_delete part hz hB zB single)
    have zF : z ∉ F := by
      intro h
      obtain ⟨X, hX, zX⟩ := tr.2 z h
      exact hz ((partition_delete part hz hB zB single).2.2.1 X hX zX)
    exact ⟨F, transversal_of_delete hB tr zF, fun h => out (clone_mem_of_notMem h zF)⟩

/-- **Lemma 3.2** (`lem:clone`), size: the new family has as many more members as `w` lies in. -/
theorem clone_card (un : Uniform k U D) (hz : z ∉ U) :
    (cloneFamily D w z).card = D.card + (D.filter (w ∈ ·)).card := by
  have fresh : ∀ F ∈ D, z ∉ F := fun F hF h => hz ((un F hF).1 h)
  have dis : Disjoint D ((D.filter (w ∈ ·)).image (fun F => F.image (Equiv.swap w z))) := by
    refine disjoint_left.mpr fun {F} hF hc => ?_
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hc
    exact fresh _ hF (z_mem_swap_image.mpr (mem_filter.mp hG).2)
  rw [cloneFamily, card_union_of_disjoint dis, card_image_of_injective _ swap_image_injective]

/-- **Lemma 3.2** (`lem:clone`), degree: `w` lies in as many members of the new family as of `D`. -/
theorem clone_degree (un : Uniform k U D) (hz : z ∉ U) :
    (cloneFamily D w z).filter (w ∈ ·) = D.filter (w ∈ ·) := by
  have fresh : ∀ F ∈ D, z ∉ F := fun F hF h => hz ((un F hF).1 h)
  ext F
  simp only [mem_filter]
  constructor
  · rintro ⟨hF, hw⟩
    exact ⟨clone_mem_of_notMem hF (fun h => clone_not_both fresh hF ⟨hw, h⟩), hw⟩
  · rintro ⟨hF, hw⟩
    exact ⟨mem_union_left _ hF, hw⟩

end

end FixingExtremum
