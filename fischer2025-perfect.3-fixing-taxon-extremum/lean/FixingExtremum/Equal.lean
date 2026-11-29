module

public import FixingExtremum.Profiles

@[expose] public section

/-! Restrict a class of equal profiles to a single representative. A
partition of the smaller universe pulls back along the map that sends
the class to its representative; a transversal pushes forward. -/
namespace FixingExtremum
variable {α : Type*} [DecidableEq α]

/-- Pull a partition back along a map onto a smaller finite universe.
Return an unmissing transversal whose image is a transversal on the
original partition, with injectivity on all its selected points. -/
private theorem pullback_transversal {U Y : Finset α} {k : ℕ} {D : Finset (Finset α)}
    {P : Finset (Finset α)} (part : IsPartition k Y P) (nc : NoCut k U D)
    (f : α → α) (maps : ∀ x ∈ U, f x ∈ Y) (onto : ∀ y ∈ Y, ∃ x ∈ U, f x = y) :
    ∃ F, F ∉ D ∧ F ⊆ U ∧ Transversal P (F.image f) ∧ Set.InjOn f ↑F := by
  classical
  let pre := fun B : Finset α => U.filter (fun x => f x ∈ B)
  let Q := P.image pre
  have mem (B : Finset α) (x : α) : x ∈ pre B ↔ x ∈ U ∧ f x ∈ B := Finset.mem_filter
  have left (B) (hB : B ∈ P) : (pre B).image f = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ((mem B x).mp hx).2
    · intro hy
      obtain ⟨x,hx,he⟩ := onto y (part.2.2.1 B hB hy)
      exact Finset.mem_image.mpr ⟨x,(mem B x).mpr ⟨hx, he ▸ hy⟩,he⟩
  have inj : Set.InjOn pre ↑P := by
    intro B hB C hC eq
    rw [← left B hB, ← left C hC, eq]
  have pQ : IsPartition k U Q := by
    refine ⟨(Finset.card_image_of_injOn inj).trans part.1, ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨y,hy⟩ := part.2.1 B hB
      obtain ⟨x,hx,he⟩ := onto y (part.2.2.1 B hB hy)
      exact ⟨x,(mem B x).mpr ⟨hx, he ▸ hy⟩⟩
    · intro T hT
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hT
      exact Finset.filter_subset _ _
    · intro T hT W hW ne
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hW
      exact Finset.disjoint_left.mpr (fun {x} hx hy =>
        Finset.disjoint_left.mp (part.2.2.2.1 B hB C hC (fun eq => ne (congrArg pre eq)))
          ((mem B x).mp hx).2 ((mem C x).mp hy).2)
    · intro x hx
      obtain ⟨B,hB,hy⟩ := part.2.2.2.2 _ (maps x hx)
      exact ⟨pre B,Finset.mem_image_of_mem _ hB, (mem B x).mpr ⟨hx,hy⟩⟩
  obtain ⟨F,trans,missing⟩ := nc Q pQ
  have inU : F ⊆ U := fun x hx => by
    obtain ⟨T,hT,xt⟩ := trans.2 x hx
    exact pQ.2.2.1 T hT xt
  have fiber (B) (hB : B ∈ P) : ∃ x, F ∩ pre B = {x} :=
    Finset.card_eq_one.mp (trans.1 (pre B) (Finset.mem_image_of_mem _ hB))
  refine ⟨F,missing,inU,⟨?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨x,hx⟩ := fiber B hB
    have eq : F.image f ∩ B = (F ∩ pre B).image f := by
      ext y
      constructor
      · intro h
        obtain ⟨inIm,hy⟩ := Finset.mem_inter.mp h
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp inIm
        exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hz,(mem _ _).mpr ⟨inU hz,hy⟩⟩,rfl⟩
      · intro h
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hf,hp⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hf, ((mem _ _).mp hp).2⟩
    simp [eq,hx]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact part.2.2.2.2 _ (maps _ (inU hx))
  · intro x hx y hy eq
    obtain ⟨B,hB,xb⟩ := part.2.2.2.2 _ (maps x (inU hx))
    obtain ⟨z,hz⟩ := fiber B hB
    have unique {w} (hw : w ∈ F) (hwb : f w ∈ B) : w = z := by
      have m := Finset.mem_inter.mpr ⟨hw, (mem B w).mpr ⟨inU hw,hwb⟩⟩
      rw [hz] at m
      exact Finset.mem_singleton.mp m
    exact (unique hx xb).trans (unique hy (eq ▸ xb)).symm

/-- Retaining just x₀ from a class A of identical profiles preserves NoCut. -/
theorem equal_profiles_noCut {U A : Finset α} {D : Finset (Finset α)} {k : ℕ}
    {x₀ : α} (inside : A ⊆ U) (rep : x₀ ∈ A)
    (same : ∀ x ∈ A, profile U A D x = profile U A D x₀) (nc : NoCut k U D) :
    NoCut k (insert x₀ (U \ A)) (D.filter (· ⊆ insert x₀ (U \ A))) := by
  classical
  let Y := insert x₀ (U \ A)
  let f := fun x => if x ∈ A then x₀ else x
  have maps (x) (hx : x ∈ U) : f x ∈ Y := by
    by_cases ha : x ∈ A <;> simp [f, Y, ha,hx]
  have fixed (y) (hy : y ∈ Y) : f y = y := by
    rcases Finset.mem_insert.mp hy with rfl | h
    · simp [f]
    · simp [f,(Finset.mem_sdiff.mp h).2]
  have yu : Y ⊆ U := by
    intro y h
    rcases Finset.mem_insert.mp h with rfl | hy
    · exact inside rep
    · exact (Finset.mem_sdiff.mp hy).1
  intro P part
  obtain ⟨F,missing,inU,trans,inj⟩ := pullback_transversal part nc f maps
    (fun y hy => ⟨y,yu hy,fixed y hy⟩)
  refine ⟨F.image f,trans,?_⟩
  intro d
  have inD := (Finset.mem_filter.mp d).1
  by_cases hits : ∃ x ∈ F, x ∈ A
  · obtain ⟨x,hF,hA⟩ := hits
    let t := F.erase x
    have outside : t ⊆ U \ A := by
      intro w hw
      obtain ⟨ne,wf⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_sdiff.mpr ⟨inU wf, fun wa => ne (inj wf hF (by simp [f,wa,hA]))⟩
    have im : F.image f = insert x₀ t := by
      have on_t : t.image f = t := (Finset.image_congr (g := id)
        (fun w hw => by simp [f,(Finset.mem_sdiff.mp (outside hw)).2])).trans Finset.image_id
      calc F.image f = (insert x t).image f := by rw [show insert x t = F from Finset.insert_erase hF]
           _ = insert x₀ t := by rw [Finset.image_insert, on_t]; simp [f,hA]
    rw [im] at inD
    have ht : t ∈ profile U A D x₀ := mem_profile_iff.mpr ⟨outside,inD⟩
    rw [← same x hA] at ht
    apply missing
    simpa [t, Finset.insert_erase hF] using (mem_profile_iff.mp ht).2
  · have im : F.image f = F := (Finset.image_congr (g := id) (fun x hx => by
      have hn : x ∉ A := fun h => hits ⟨x,hx,h⟩
      simp [f,hn])).trans Finset.image_id
    exact missing (im ▸ inD)

/-- Members supplied by the deleted vertices' profiles are disjoint from
the restricted family. No agreement between the profiles is needed here. -/
theorem deleted_profile_count {U A : Finset α} {D : Finset (Finset α)} {x₀ : α}
    (rep : x₀ ∈ A) {r : ℕ} (lower : ∀ x ∈ A, r ≤ (profile U A D x).card) :
    (D.filter (· ⊆ insert x₀ (U \ A))).card + (A.card - 1) * r ≤ D.card := by
  classical
  let B := A.erase x₀
  let Y := insert x₀ (U \ A)
  let keep := D.filter (· ⊆ Y)
  let deleted := D \ keep
  have incl (x) (hx : x ∈ B) : profile U A D x ⊆ profile U B deleted x := by
    intro t ht
    obtain ⟨out,hD⟩ := mem_profile_iff.mp ht
    apply mem_profile_iff.mpr
    refine ⟨?_, Finset.mem_sdiff.mpr ⟨hD,?_⟩⟩
    · exact fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (out hz)).1,
        fun h => (Finset.mem_sdiff.mp (out hz)).2 (Finset.mem_of_mem_erase h)⟩
    · intro inKeep
      have inY := (Finset.mem_filter.mp inKeep).2 (Finset.mem_insert_self x t)
      rcases Finset.mem_insert.mp inY with eq | h
      · exact (Finset.mem_erase.mp hx).1 eq
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_of_mem_erase hx)
  have small (x) (hx : x ∈ B) : r ≤ (profile U B deleted x).card :=
    (lower _ (Finset.mem_of_mem_erase hx)).trans (Finset.card_le_card (incl x hx))
  have total : B.card * r ≤ deleted.card := by
    have h : B.card * r ≤ ∑ x ∈ B, (profile U B deleted x).card := by
      simpa using Finset.sum_le_sum small
    exact h.trans ((profile_sum_le_singletons U B deleted).trans (Finset.card_filter_le _ _))
  have cardB : B.card = A.card - 1 := Finset.card_erase_of_mem rep
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· ⊆ Y) D)
  change deleted.card + keep.card = D.card at partition
  change keep.card + (A.card - 1) * r ≤ D.card
  rw [← cardB]
  omega

end FixingExtremum
