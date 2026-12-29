module

public import FixingExtremum.Base

@[expose] public section

/-! Two successive applications of the partition condition, each followed
by a stability replacement, force three distinct missing sets through
any given point. -/
namespace FixingExtremum
variable {α : Type*} [DecidableEq α]

private def remainder (U S B : Finset α) := U \ (S ∪ B)

private theorem two_parts_completion {k : Nat} {U S B : Finset α} {D : Finset (Finset α)}
    (cut : NoCut k U D) (count : S.card + 2 = k) (su : S ⊆ U) (bu : B ⊆ U)
    (apart : Disjoint S B) (bn : B.Nonempty) (cn : (remainder U S B).Nonempty) :
    ∃ b ∈ B, ∃ c ∈ remainder U S B, insert c (insert b S) ∉ D := by
  classical
  let C := remainder U S B
  let singles := S.image (fun x => ({x} : Finset α))
  let P := insert C (insert B singles)
  have sc : Disjoint S C := Finset.disjoint_left.mpr fun _ hs hc =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ hs)
  have bc : Disjoint B C := Finset.disjoint_left.mpr fun _ hb hc =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ hb)
  have cu : C ⊆ U := Finset.sdiff_subset
  have BneC : B ≠ C := fun eq => by
    obtain ⟨b, hb⟩ := bn
    exact Finset.disjoint_left.mp bc hb (eq ▸ hb)
  have nB : B ∉ singles := by
    intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact Finset.disjoint_left.mp apart hx (by simp)
  have nC : C ∉ singles := by
    intro h
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h
    exact Finset.disjoint_left.mp sc hx (by rw [← eq]; simp)
  have part : IsPartition k U P := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h : C ∉ insert B singles := by simp [Ne.symm BneC,nC]
      have inj : Function.Injective (fun x : α => ({x} : Finset α)) := fun x y h => by simpa using h
      rw [show P = insert C (insert B singles) from rfl, Finset.card_insert_of_notMem h,
        Finset.card_insert_of_notMem nB, Finset.card_image_of_injective _ inj]
      omega
    · intro T hT
      simp only [P, Finset.mem_insert, singles, Finset.mem_image] at hT
      rcases hT with rfl | rfl | ⟨x, _, rfl⟩
      · exact cn
      · exact bn
      · simp
    · intro T hT
      simp only [P, Finset.mem_insert, singles, Finset.mem_image] at hT
      rcases hT with rfl | rfl | ⟨x, hx, rfl⟩
      · exact cu
      · exact bu
      · exact Finset.singleton_subset_iff.mpr (su hx)
    · intro T hT W hW ne
      simp only [P, Finset.mem_insert, singles, Finset.mem_image] at hT hW
      rcases hT with eqT | eqT | ⟨x, hx, eqT⟩ <;>
        rcases hW with eqW | eqW | ⟨y, hy, eqW⟩ <;> subst T <;> subst W
      · contradiction
      · exact bc.symm
      · exact sc.symm.mono_right (Finset.singleton_subset_iff.mpr hy)
      · exact bc
      · contradiction
      · exact apart.symm.mono_right (Finset.singleton_subset_iff.mpr hy)
      · exact sc.mono_left (Finset.singleton_subset_iff.mpr hx)
      · exact apart.mono_left (Finset.singleton_subset_iff.mpr hx)
      · simp_all
    · intro x hx
      by_cases hs : x ∈ S
      · exact ⟨{x}, by simp [P, singles, hs], by simp⟩
      by_cases hb : x ∈ B
      · exact ⟨B, by simp [P], hb⟩
      · exact ⟨C, by simp [P], Finset.mem_sdiff.mpr ⟨hx, by simp [hs,hb]⟩⟩
  obtain ⟨F, hF, bad⟩ := cut P part
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hF.1 B (by simp [P]))
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hF.1 C (by simp [P]))
  have hb' : b ∈ F ∩ B := by rw [hb]; simp
  have hc' : c ∈ F ∩ C := by rw [hc]; simp
  have sF : S ⊆ F := by
    intro x hx
    have h1 := hF.1 {x} (by simp [P,singles,hx])
    by_contra hn
    simp [Finset.inter_singleton_of_notMem hn] at h1
  refine ⟨b, (Finset.mem_inter.mp hb').2, c, (Finset.mem_inter.mp hc').2, ?_⟩
  suffices F = insert c (insert b S) by rwa [← this]
  ext x
  constructor
  · intro hx
    have xu : x ∈ U := by
      obtain ⟨T, hT, hxt⟩ := hF.2 x hx
      exact part.2.2.1 T hT hxt
    by_cases xs : x ∈ S
    · simp [xs]
    by_cases xb : x ∈ B
    · have hxb : x ∈ ({b} : Finset α) := hb ▸ Finset.mem_inter.mpr ⟨hx,xb⟩
      simp_all
    · have xc : x ∈ C := Finset.mem_sdiff.mpr ⟨xu, by simp [xs,xb]⟩
      have hxc : x ∈ ({c} : Finset α) := hc ▸ Finset.mem_inter.mpr ⟨hx,xc⟩
      simp_all
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_inter.mp hc').1
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_inter.mp hb').1
    · exact sF hx

/-- A completion missing from D for a fixed nonempty (k-1)-subset. -/
private theorem one_part_completion {k : Nat} {U A : Finset α} {D : Finset (Finset α)}
    (cut : NoCut k U D) (size : A.card + 1 = k) (au : A ⊆ U)
    (an : A.Nonempty) (rest : (U \ A).Nonempty) :
    ∃ d ∈ U, d ∉ A ∧ insert d A ∉ D := by
  classical
  obtain ⟨a, ha⟩ := an
  have union_eq : A.erase a ∪ {a} = A := by
    ext z
    by_cases e : z = a <;> simp_all
  have rem_eq : remainder U (A.erase a) {a} = U \ A := by
    simp [remainder, union_eq]
  have count : (A.erase a).card + 2 = k := by
    have := Finset.card_erase_add_one ha
    omega
  obtain ⟨b, hb, d, hd, hbad⟩ := two_parts_completion cut count
    ((Finset.erase_subset ..).trans au) (Finset.singleton_subset_iff.mpr (au ha))
    (by simp) (Finset.singleton_nonempty a) (rem_eq ▸ rest)
  obtain rfl := Finset.mem_singleton.mp hb
  rw [rem_eq] at hd
  exact ⟨d, (Finset.mem_sdiff.mp hd).1, (Finset.mem_sdiff.mp hd).2, by simpa [ha] using hbad⟩

/-- **Lemma 2.2** (`lem:degree`). In every uniformity k ≥ 2, a stable nonempty missing family whose
complement meets every k-partition has at least three edges at each vertex. -/
theorem degree_at_least_three {k : Nat} {U : Finset α} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (du : Uniform k U D) (stable : Stable U D)
    (cut : NoCut k U D) (nonempty : D.Nonempty) {v : α} (hv : v ∈ U) :
    3 ≤ (D.filter fun F => v ∈ F).card := by
  classical
  obtain ⟨F, hfD, hvF⟩ : ∃ F ∈ D, v ∈ F := by
    obtain ⟨H, hH⟩ := nonempty
    by_cases h : v ∈ H
    · exact ⟨H, hH, h⟩
    · obtain ⟨x, _, h'⟩ := stable H hH v hv h
      exact ⟨_, h', Finset.mem_insert_self ..⟩
  let A := F.erase v
  have hA : A.card + 1 = k := (Finset.card_erase_add_one hvF).trans (du F hfD).2
  have au : A ⊆ U := (Finset.erase_subset ..).trans (du F hfD).1
  have va : v ∉ A := Finset.notMem_erase _ _
  have F_eq : insert v A = F := Finset.insert_erase hvF
  obtain ⟨d, hdU, hdA, missing⟩ := one_part_completion cut hA au
    (Finset.card_pos.mp (by omega)) ⟨v, Finset.mem_sdiff.mpr ⟨hv,va⟩⟩
  have dv : d ≠ v := fun h => missing (by simpa [h, F_eq] using hfD)
  have hdF : d ∉ F := by rw [← F_eq]; simp [dv, hdA]
  obtain ⟨x, hxF, hhD⟩ := stable F hfD d hdU hdF
  have xv : x ≠ v := fun h => missing (by simpa [h,A] using hhD)
  have hxA : x ∈ A := Finset.mem_erase.mpr ⟨xv, hxF⟩
  let S := A.erase x
  have xS : x ∉ S := Finset.notMem_erase _ _
  have vs : v ∉ S := fun h => va (Finset.mem_of_mem_erase h)
  have ds : d ∉ S := fun h => hdA (Finset.mem_of_mem_erase h)
  have dx : d ≠ x := fun h => hdA (h ▸ hxA)
  have xS_eq : insert x S = A := Finset.insert_erase hxA
  have hh_eq : insert v (insert d S) = insert d (F.erase x) := by
    ext z
    simp [S, A]
    grind
  have first : insert v (insert x S) ∈ D := by rwa [xS_eq, F_eq]
  have second : insert v (insert d S) ∈ D := hh_eq ▸ hhD
  have both (b) (hb : b ∈ ({x,d} : Finset α)) : insert v (insert b S) ∈ D := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact first
    · exact second
  have size : S.card + 2 = k := by
    have h : S.card + 1 = A.card := Finset.card_erase_add_one hxA
    omega
  have xu : x ∈ U := au hxA
  have bu : ({x,d} : Finset α) ⊆ U := by simp [Finset.insert_subset_iff, xu, hdU]
  have apart : Disjoint S {x,d} := by simp [xS,ds]
  have vr : v ∈ remainder U S {x,d} := by simp [remainder,hv,vs,xv.symm,dv.symm]
  obtain ⟨b, hb, c, hc, bad⟩ := two_parts_completion cut size
    ((Finset.erase_subset ..).trans au) bu apart (Finset.insert_nonempty ..) ⟨v,vr⟩
  have W := both b hb
  have cv : c ≠ v := fun h => bad (h ▸ W)
  have outside := (Finset.mem_sdiff.mp hc).2
  have cs : c ∉ S := fun h => outside (Finset.mem_union_left _ h)
  have cboth : c ∉ ({x,d} : Finset α) := fun h => outside (Finset.mem_union_right _ h)
  have cb : c ≠ b := fun h => cboth (h ▸ hb)
  obtain ⟨t, _, hg⟩ := stable _ W c (Finset.mem_sdiff.mp hc).1 (by simp [cv, cb, cs])
  have bv : b ≠ v := by
    rcases Finset.mem_insert.mp hb with eq | h
    · exact eq ▸ xv
    · exact (Finset.mem_singleton.mp h) ▸ dv
  have tv : t ≠ v := by
    rintro rfl
    apply bad
    simpa [Finset.erase_insert, vs, bv.symm] using hg
  let G := insert c ((insert v (insert b S)).erase t)
  have cg : c ∈ G := Finset.mem_insert_self ..
  have vg : v ∈ G := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨tv.symm, Finset.mem_insert_self ..⟩)
  let F₁ := insert v (insert x S)
  let F₂ := insert v (insert d S)
  have dF₁ : d ∉ F₁ := by simp [F₁,dv,dx,ds]
  have dF₂ : d ∈ F₂ := by simp [F₂]
  have n12 : F₁ ≠ F₂ := fun h => dF₁ (h ▸ dF₂)
  have cx : c ≠ x := fun h => cboth (by simp [h])
  have cd : c ≠ d := fun h => cboth (by simp [h])
  have n1G : F₁ ≠ G := fun h => (show c ∉ F₁ by simp [F₁,cv,cx,cs]) (h ▸ cg)
  have n2G : F₂ ≠ G := fun h => (show c ∉ F₂ by simp [F₂,cv,cd,cs]) (h ▸ cg)
  have sub : ({F₁,F₂,G} : Finset (Finset α)) ⊆ D.filter fun H => v ∈ H := by
    intro H hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨first, Finset.mem_insert_self ..⟩
    · exact Finset.mem_filter.mpr ⟨second, Finset.mem_insert_self ..⟩
    · exact Finset.mem_filter.mpr ⟨hg, vg⟩
  simpa [n12, n1G, n2G] using Finset.card_le_card sub

end FixingExtremum
