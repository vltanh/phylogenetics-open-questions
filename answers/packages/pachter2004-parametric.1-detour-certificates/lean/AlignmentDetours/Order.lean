module
public import AlignmentDetours.Defs

public section

namespace AlignmentDetours

theorem cost_add {J : Type} [Fintype J] (w : J → ℝ) (a b : Summary J) :
    cost w (a+b) = cost w a + cost w b := by
  simp [cost, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem cost_sub {J : Type} [Fintype J] (w : J → ℝ) (a b : Summary J) :
    cost w (a-b) = cost w a - cost w b := by
  simp [cost, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem costLess_translate {J : Type} [Fintype J] [LinearOrder J]
    (w : J → ℝ) (a b c : Summary J) :
    CostLess w (a+c) (b+c) ↔ CostLess w a b := by
  simp [CostLess, LexFeatureLess, cost_add, Pi.add_apply]

private noncomputable def key {J : Type} [Fintype J] [LinearOrder J]
    (w : J → ℝ) (a : Summary J) : ℝ ×ₗ Lex (Summary J) :=
  toLex (cost w a, toLex a)

private theorem key_iff {J : Type} [Fintype J] [LinearOrder J] (w : J → ℝ) (a b : Summary J) :
    key w a < key w b ↔ CostLess w a b := by
  rw [Prod.Lex.lt_iff]
  rfl

private theorem two_survivors {J : Type} [Fintype J] [LinearOrder J] (w : J → ℝ)
    (A : Set (Summary J)) (finite : A.Finite) (u : Summary J) (hu : u ∈ A)
    (hn : ¬ AmongTwo w A u) :
    ∃ a, AmongTwo w A a ∧ ∃ b, AmongTwo w A b ∧ a ≠ b ∧ CostLess w a u ∧ CostLess w b u := by
  classical
  have dominated : ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ CostLess w b u ∧ CostLess w c u := by
    by_contra h
    exact hn ⟨hu,h⟩
  obtain ⟨x, hx, y, hy, hxy, hxu, hyu⟩ := dominated
  let S := finite.toFinset
  have mem : ∀ a, a ∈ S ↔ a ∈ A := fun _ => Set.Finite.mem_toFinset finite
  obtain ⟨a, ha, best⟩ := Finset.exists_min_image S (key w) ⟨x,(mem x).mpr hx⟩
  have active : ∃ z ∈ S.erase a, CostLess w z u := by
    by_cases hxa : x = a
    · exact ⟨y, Finset.mem_erase.mpr ⟨by simpa [hxa, ne_comm] using hxy, (mem y).mpr hy⟩, hyu⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hxa, (mem x).mpr hx⟩, hxu⟩
  obtain ⟨z, hz, hzu⟩ := active
  obtain ⟨b, hb, second⟩ := Finset.exists_min_image (S.erase a) (key w) ⟨z,hz⟩
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
  have bbefore : key w b < key w u := (second z hz).trans_lt ((key_iff _ _ _).mpr hzu)
  have afirst : AmongTwo w A a := by
    refine ⟨(mem a).mp ha, ?_⟩
    rintro ⟨c, hc, _, _, _, hc', _⟩
    exact (not_lt_of_ge (best c ((mem c).mpr hc))) ((key_iff _ _ _).mpr hc')
  have onlyA (c : Summary J) (hc : c ∈ A) (hc' : CostLess w c b) : c = a := by
    by_contra h
    exact (not_lt_of_ge (second c (Finset.mem_erase.mpr ⟨h,(mem c).mpr hc⟩)))
      ((key_iff _ _ _).mpr hc')
  have bsecond : AmongTwo w A b := by
    refine ⟨(mem b).mp hbS, ?_⟩
    rintro ⟨c, hc, d, hd, hcd, hc', hd'⟩
    exact hcd ((onlyA c hc hc').trans (onlyA d hd hd').symm)
  exact ⟨a, afirst, b, bsecond, hba.symm, (key_iff _ _ _).mp ((best b hbS).trans_lt bbefore),
    (key_iff _ _ _).mp bbefore⟩

theorem two_best_survive_translation {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    (w : J → ℝ) (A : I → Set (Summary J)) (delta : I → Summary J)
    (hfinite : ∀ i, (A i).Finite) (v : Summary J) :
    AmongTwo w (TranslatedUnion A delta) v ↔
    AmongTwo w (TranslatedUnion (fun i => {u | AmongTwo w (A i) u}) delta) v := by
  let all := TranslatedUnion A delta
  let kept := TranslatedUnion (fun i => {u | AmongTwo w (A i) u}) delta
  change AmongTwo w all v ↔ AmongTwo w kept v
  have sub : kept ⊆ all := by
    rintro _ ⟨i,u,hu,rfl⟩
    exact ⟨i,u,hu.1,rfl⟩
  have missing (z : Summary J) (hz : z ∈ all) (hn : z ∉ kept) :
      ∃ a ∈ kept, ∃ b ∈ kept, a ≠ b ∧ CostLess w a z ∧ CostLess w b z := by
    obtain ⟨i,u,hu,rfl⟩ := hz
    have hi : ¬AmongTwo w (A i) u := fun h => hn ⟨i,u,h,rfl⟩
    obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := two_survivors w (A i) (hfinite i) u hu hi
    exact ⟨a+delta i, ⟨i,a,ha,rfl⟩, b+delta i, ⟨i,b,hb,rfl⟩,
      fun h => hab (add_right_cancel h),
      (costLess_translate w a u (delta i)).mpr ha', (costLess_translate w b u (delta i)).mpr hb'⟩
  have trans (a b c : Summary J) (hab : CostLess w a b) (hbc : CostLess w b c) :
      CostLess w a c :=
    (key_iff _ _ _).mp (((key_iff _ _ _).mpr hab).trans ((key_iff _ _ _).mpr hbc))
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨by_contra (fun hn => h (by
      obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := missing v hv hn
      exact ⟨a,sub ha,b,sub hb,hab,ha',hb'⟩)), ?_⟩
    rintro ⟨a,ha,b,hb,hab,ha',hb'⟩
    exact h ⟨a,sub ha,b,sub hb,hab,ha',hb'⟩
  · rintro ⟨hv, h⟩
    refine ⟨sub hv, ?_⟩
    rintro ⟨a,ha,b,hb,hab,ha',hb'⟩
    by_cases hay : a ∈ kept
    · by_cases hby : b ∈ kept
      · exact h ⟨a,hay,b,hby,hab,ha',hb'⟩
      · obtain ⟨c,hc,d,hd,hcd,hc',hd'⟩ := missing b hb hby
        exact h ⟨c,hc,d,hd,hcd,trans c b v hc' hb',trans d b v hd' hb'⟩
    · obtain ⟨c,hc,d,hd,hcd,hc',hd'⟩ := missing a ha hay
      exact h ⟨c,hc,d,hd,hcd,trans c a v hc' ha',trans d a v hd' ha'⟩

end AlignmentDetours
