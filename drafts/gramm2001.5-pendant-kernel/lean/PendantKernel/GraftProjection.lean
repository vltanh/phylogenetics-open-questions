module
public import PendantKernel.CertifiedQuartets
@[expose] public section
namespace PendantKernel

private theorem image_ext_in (q A B : Finset Nat) (f : Nat → Nat)
    (inj : Set.InjOn f q) (hA : A ⊆ q) (hB : B ⊆ q)
    (heq : A.image f = B.image f) : A = B := by
  ext x
  constructor
  · intro hx
    have hf : f x ∈ B.image f := heq ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y,hy,hfy⟩ := Finset.mem_image.mp hf
    have xy : x = y := inj (hA hx) (hB hy) hfy.symm
    simpa only [xy] using hy
  · intro hx
    have hf : f x ∈ A.image f := heq.symm ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y,hy,hfy⟩ := Finset.mem_image.mp hf
    have xy : x = y := inj (hB hx) (hA hy) hfy.symm
    simpa only [xy] using hy

private theorem image_diff_in (q s : Finset Nat) (f : Nat → Nat)
    (inj : Set.InjOn f q) (sub : s ⊆ q) :
    (q\s).image f = q.image f \ s.image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image_of_mem f (Finset.mem_sdiff.mp hx).1, ?_⟩
    intro hi
    obtain ⟨z,hz,hzfx⟩ := Finset.mem_image.mp hi
    have heq : z = x := inj (sub hz) (Finset.mem_sdiff.mp hx).1 hzfx
    subst z
    exact (Finset.mem_sdiff.mp hx).2 hz
  · intro hy
    obtain ⟨hq,hs⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr
      ⟨hx, fun h => hs (Finset.mem_image_of_mem f h)⟩)

/-- The projection of a transversal quartet onto its distinct group labels. -/
def Aligned (roots : Nat → Tree) (U : Tree) (q : Finset Nat) (f : Nat → Nat) :=
  (∀ x ∈ q, f x ∈ leaves U) ∧
  ∀ x ∈ q, ∀ i ∈ leaves U, x ∈ (leaves (roots i)).toFinset ↔ f x = i

theorem image_inter_blocks (roots : Nat → Tree) (U : Tree) (q : Finset Nat)
    (f : Nat → Nat) (aligned : Aligned roots U q f) (C : Finset Nat)
    (hC : C ⊆ (leaves U).toFinset) :
    (q ∩ C.biUnion (fun i => (leaves (roots i)).toFinset)).image f = q.image f ∩ C := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
    have hxi' := (aligned.2 x (Finset.mem_inter.mp hx).1 i (by simpa using hC hi)).mp hxi
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_inter.mp hx).1,
      hxi'.symm ▸ hi⟩
  · intro hy
    obtain ⟨himage,hCmem⟩ := Finset.mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp himage
    apply Finset.mem_image_of_mem
    exact Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr
      ⟨f x,hCmem,(aligned.2 x hx (f x) (aligned.1 x hx)).mpr rfl⟩⟩

theorem inner_inter_small (roots : Nat → Tree) (U : Tree) (q : Finset Nat)
    (f : Nat → Nat) (aligned : Aligned roots U q f) (inj : Set.InjOn f q)
    (i : Nat) (hi : i ∈ leaves U) (D : Finset Nat) (hD : D ⊆ (leaves (roots i)).toFinset) :
    (q ∩ D).card ≤ 1 := by
  have sub : (q ∩ D).image f ⊆ {i} := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simpa only [Finset.mem_singleton] using
      (aligned.2 x (Finset.mem_inter.mp hx).1 i hi).mp (hD (Finset.mem_inter.mp hx).2)
  have card := Finset.card_le_card sub
  have imcard : ((q ∩ D).image f).card = (q ∩ D).card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy =>
      inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy)
  simpa only [imcard, Finset.card_singleton] using card

theorem apart_graft_injective (roots : Nat → Tree) (U : Tree) (q s : Finset Nat)
    (hq : q.card = 4) (hs : s.card = 2) (sub : s ⊆ q) (f : Nat → Nat)
    (aligned : Aligned roots U q f) (inj : Set.InjOn f q) :
    apart (graft roots U) q s = apart U (q.image f) (s.image f) := by
  have compCard : (q\s).card = 2 := by rw [Finset.card_sdiff_of_subset sub,hq,hs]
  have imdiff := image_diff_in q s f inj sub
  apply Bool.eq_iff_iff.mpr
  rw [apart_iff, apart_iff]
  constructor
  · rintro ⟨D,hD,hside⟩
    rcases clades_graft_cases roots U D hD with ⟨C,hC,rfl⟩ | ⟨i,hi,hDi⟩
    · refine ⟨C,hC,?_⟩
      have imageInter := image_inter_blocks roots U q f aligned C (clades_subset U C hC)
      rcases hside with heq | heq
      · left
        rw [heq] at imageInter
        exact imageInter.symm
      · right
        rw [heq,imdiff] at imageInter
        exact imageInter.symm
    · have small := inner_inter_small roots U q f aligned inj i hi D (clades_subset (roots i) D hDi)
      rcases hside with heq | heq
      · rw [heq,hs] at small; omega
      · rw [heq,compCard] at small; omega
  · rintro ⟨C,hC,hside⟩
    let D := C.biUnion (fun i => (leaves (roots i)).toFinset)
    refine ⟨D,clades_graft_outer roots U C hC,?_⟩
    have imageInter := image_inter_blocks roots U q f aligned C (clades_subset U C hC)
    rcases hside with heq | heq
    · left
      apply image_ext_in q (q ∩ D) s f inj Finset.inter_subset_left sub
      exact imageInter.trans heq
    · right
      apply image_ext_in q (q ∩ D) (q\s) f inj Finset.inter_subset_left Finset.sdiff_subset
      exact (imageInter.trans heq).trans imdiff.symm

end PendantKernel
