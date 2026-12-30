module

public import RareDiscordance.CladeDefs
public import RareDiscordance.Triples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {Y X : Type*} [Fintype Y] [Fintype X] {C D : Finset (Finset Y)}

/-- `lem:clade` A nonempty clade is characterized by its displayed triples. -/
theorem clade_characterization (hC : Hierarchy C) (A : Finset Y) :
    A ∈ C ↔ A.Nonempty ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z ∉ A, Displays C x y z := by
  classical
  constructor
  · exact fun h => ⟨hC.2.2.1 A h,
      fun _ hx _ hy _ _ hz => ⟨A,h,hx,hy,hz⟩⟩
  rintro ⟨⟨x,hx⟩,h⟩
  let S := C.filter (fun B => A ⊆ B)
  have hs : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨hC.1,Finset.subset_univ _⟩⟩
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image S Finset.card hs
  obtain ⟨hb,hab⟩ := Finset.mem_filter.mp hB
  suffices B ⊆ A by rwa [Finset.Subset.antisymm hab this]
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn
  let T := C.filter (fun U => x ∈ U ∧ z ∉ U)
  have hxz : z ≠ x := fun e => hz' (e.symm ▸ hx)
  have ht : T.Nonempty := ⟨{x}, Finset.mem_filter.mpr ⟨hC.2.1 x, by simp [hxz]⟩⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image T Finset.card ht
  obtain ⟨hu,hux,huz⟩ := Finset.mem_filter.mp hU
  have hau : A ⊆ U := by
    intro y hy
    by_cases he : x = y
    · exact he ▸ hux
    obtain ⟨V,hv,hvx,hvy,hvz⟩ := h x hx y hy he z hz'
    rcases hC.2.2.2 V hv U hu x hvx hux with huv | huv
    · exact huv hvy
    · have hui := Finset.eq_of_subset_of_card_le huv (hmax V
        (Finset.mem_filter.mpr ⟨hv,hvx,hvz⟩))
      exact hui.symm ▸ hvy
  have hun : ¬B ⊆ U := fun he => huz (he hz)
  have hu' := (hC.2.2.2 U hu B hb x hux (hab hx)).resolve_right hun
  exact (Finset.card_lt_card ⟨hu',hun⟩).not_ge (hmin U (Finset.mem_filter.mpr ⟨hu,hau⟩))

/-- `lem:clade` Distinct hierarchies disagree on some rooted triple. -/
theorem hierarchy_separation (hC : Hierarchy C) (hD : Hierarchy D) (hd : C ≠ D) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬(Displays C x y z ↔ Displays D x y z) := by
  by_contra! h
  apply hd
  ext A
  rw [clade_characterization hC, clade_characterization hD]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hxy =>
    forall_congr' fun z => forall_congr' fun hz => ?_
  exact h x y z hxy (fun he => hz (he ▸ hx)) (fun he => hz (he ▸ hy))

/-- `thm:sharp` Distinct projected hierarchies have the same variation lower bound. -/
theorem topology_separation (f : Y → Y → Y → X → Fin 3) (u : ℝ)
    (p q : X → ℝ) (hp : TripleModel f u C p) (hq : TripleModel f u D q) (hd : C ≠ D) :
    1 - u ≤ distance p q := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hne⟩ := hierarchy_separation hp.1 hq.1 hd
  obtain ⟨i,s,hi,hs,hf⟩ := hp.2.2 x y z hxy hxz hyz
  obtain ⟨j,t,hj,ht,hg⟩ := hq.2.2 x y z hxy hxz hyz
  have h : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
  exact restricted_distance _ _ hp.2.1 hq.2.1 _ _ _ h _ _ _ hs ht hf hg

/-- `thm:sharp` Below the threshold a compatible law determines the hierarchy. -/
theorem uniform_recovery (f : Y → Y → Y → X → Fin 3) (u e : ℝ)
    (p q r : X → ℝ) (hp : TripleModel f u C p) (hq : TripleModel f u D q)
    (hu : u ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hg : e < (1 - u) / (2 - u))
    (hr : ProbabilityVector r) (h₁ : Compatible e p r) (h₂ : Compatible e q r) :
    C = D := by
  by_contra hd
  have h := (intersection _ _ _ hp.2.1 hq.2.1 he).mp ⟨r,hr,h₁,h₂⟩
  have ht := mul_le_mul_of_nonneg_left (topology_separation f u p q hp hq hd)
    (sub_nonneg.mpr he.2)
  rw [lt_div_iff₀ (by linarith)] at hg
  linarith

end RareDiscordance
