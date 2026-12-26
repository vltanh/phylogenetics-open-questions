import ClockSearch.Compact
import ClockSearch.Projection
import ClockSearch.Interval

noncomputable section
open Finset
open scoped Classical

namespace ClockSearch

theorem box_midpoint_interior {M : Type*} {lo hi : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i) :
    Interior (boxCenter lo hi) := by
  intro i
  dsimp [boxCenter]
  constructor <;> linarith [(hlo i).1,(hhi i).2,hstrict i]

theorem box_midpoint_distance {M : Type*} {lo hi z : M → ℝ} {r : ℝ}
    (hz : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    ∀ i, |z i-boxCenter lo hi i| ≤ r := by
  intro i
  apply abs_le.mpr
  dsimp [boxCenter]
  constructor <;> linarith [(hz i).1,(hz i).2,hwidth i]

theorem midpoint_upper_certificate {M : Type*} (f : (M → ℝ) → ℝ) {C r : ℝ}
    (hf : CubeLipschitz f C) (hr : 0 ≤ r) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i)
    (hz : Cube z) (hbox : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    f z ≤ f (boxCenter lo hi)+C*r := by
  have hc := box_midpoint_interior hlo hhi hstrict
  have h := hf z (boxCenter lo hi) hz (fun i => ⟨(hc i).1.le,(hc i).2.le⟩)
    r hr (box_midpoint_distance hbox hwidth)
  linarith [(abs_le.mp h).2]

theorem box_bisect_cover {M : Type*} [DecidableEq M]
    (lo hi z : M → ℝ) (j : M) (hbox : BoxContains lo hi z) :
    BoxContains lo (Function.update hi j ((lo j+hi j)/2)) z ∨
    BoxContains (Function.update lo j ((lo j+hi j)/2)) hi z := by
  by_cases h : z j ≤ (lo j+hi j)/2
  · left
    intro i
    by_cases hij : i=j
    · subst i
      simpa using And.intro (hbox j).1 h
    · simpa [Function.update_of_ne hij] using hbox i
  · right
    intro i
    by_cases hij : i=j
    · subst i
      simpa using And.intro (le_of_lt (lt_of_not_ge h)) (hbox j).2
    · simpa [Function.update_of_ne hij] using hbox i

theorem scalar_grid_cover {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ v : Fin q, (v:ℝ)/(q:ℝ) ≤ x ∧ x ≤ ((v:ℝ)+1)/(q:ℝ) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  by_cases hx1 : x=1
  · refine ⟨⟨q-1,by omega⟩,?_,?_⟩
    · apply (div_le_iff₀ hqr).mpr
      have hle : ((q-1:ℕ):ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      simpa [hx1] using hle
    · have hcast : ((q-1:ℕ):ℝ)+1=q := by
        exact_mod_cast Nat.sub_add_cancel hq
      simp only [Fin.val_mk,hx1]
      rw [hcast,div_self hqr.ne']
  · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hf : ⌊(q:ℝ)*x⌋₊ < q := (Nat.floor_lt (mul_nonneg hqr.le hx.1)).mpr
      (by nlinarith)
    refine ⟨⟨⌊(q:ℝ)*x⌋₊,hf⟩,?_,?_⟩
    · apply (div_le_iff₀ hqr).mpr
      have h := Nat.floor_le (mul_nonneg hqr.le hx.1)
      simpa [mul_comm] using h
    · apply (le_div_iff₀ hqr).mpr
      have h := Nat.lt_floor_add_one ((q:ℝ)*x)
      dsimp
      nlinarith

theorem dyadic_grid_cover {M : Type*} (D : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (2^D), BoxContains (gridLo (2^D) v) (gridHi (2^D) v) z := by
  classical
  have hq : 0 < 2^D := pow_pos (by decide) D
  choose v hv using fun i => scalar_grid_cover hq (hz i)
  exact ⟨v,hv⟩

theorem grid_box_properties {M : Type*} {q : ℕ} (hq : 0 < q) (v : M → Fin q) :
    Cube (gridLo q v) ∧ Cube (gridHi q v) ∧
    (∀ i, gridLo q v i < gridHi q v i) ∧
    ∀ i, gridHi q v i-gridLo q v i = 1/(q:ℝ) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlo : Cube (gridLo q v) := by
    intro i
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hqr.le
    · apply (div_le_one hqr).mpr
      exact_mod_cast (v i).isLt.le
  have hhi : Cube (gridHi q v) := by
    intro i
    constructor
    · exact div_nonneg (by positivity) hqr.le
    · apply (div_le_one hqr).mpr
      exact_mod_cast Nat.succ_le_iff.mpr (v i).isLt
  refine ⟨hlo,hhi,?_,?_⟩
  · intro i
    apply (div_lt_div_iff_of_pos_right hqr).mpr
    norm_num
  · intro i
    dsimp [gridLo,gridHi]
    ring

theorem finite_dyadic_epsilon {T M : Type*}
    [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → f u z ≤
          f t (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  classical
  obtain ⟨D,hD⟩ := finite_dyadic_depth hC hε
  have hq : 0 < 2^D := pow_pos (by decide) D
  letI : Nonempty (Fin (2^D)) := ⟨⟨0,hq⟩⟩
  obtain ⟨best,hbest,hmax⟩ := (univ : Finset (T × (M → Fin (2^D)))).exists_max_image
    (fun p => f p.1 (boxCenter (gridLo (2^D) p.2) (gridHi (2^D) p.2))) univ_nonempty
  have hb := grid_box_properties hq best.2
  refine ⟨D,hD,best.1,best.2,box_midpoint_interior hb.1 hb.2.1 hb.2.2.1,?_⟩
  intro u z hz
  obtain ⟨v,hv⟩ := dyadic_grid_cover D hz
  have hp := grid_box_properties hq v
  have hwidth : ∀ i, gridHi (2^D) v i-gridLo (2^D) v i ≤
      2*(1/(2:ℝ)^(D+1)) := by
    intro i
    rw [hp.2.2.2 i]
    push_cast
    have heq : (1:ℝ)/(2:ℝ)^D = 2*(1/(2:ℝ)^(D+1)) := by
      rw [pow_succ]
      have hn : (2:ℝ)^D ≠ 0 := by positivity
      field_simp
      <;> ring
    exact heq.le
  have hu := midpoint_upper_certificate (f u) (hf u) (by positivity)
    hp.1 hp.2.1 hp.2.2.1 hz hv hwidth
  have hm := hmax (u,v) (mem_univ _)
  dsimp at hm
  have he : C*(1/(2:ℝ)^(D+1)) = C/(2:ℝ)^(D+1) := by ring
  rw [he] at hu
  linarith

theorem no_expansion_at_depth {C ε value incumbent upper : ℝ} {D : ℕ}
    (hdepth : C/(2:ℝ)^(D+1) ≤ ε) (hvalue : value ≤ incumbent)
    (hupper : upper ≤ value+C/(2:ℝ)^(D+1)) :
    ¬incumbent+ε < upper := by linarith

theorem split_depth_cap {M : Type*} [DecidableEq M] (depth : M → ℕ)
    (D : ℕ) (j : M) (hcap : ∀ i, depth i ≤ D)
    (hmin : ∀ i, depth j ≤ depth i) (hbelow : ∃ i, depth i < D) :
    ∀ i, Function.update depth j (depth j+1) i ≤ D := by
  obtain ⟨k,hk⟩ := hbelow
  have hj : depth j < D := (hmin k).trans_lt hk
  intro i
  by_cases hij : i=j
  · subst i
    simp only [Function.update_self]
    omega
  · simpa [Function.update_of_ne hij] using hcap i

theorem total_depth_cap {M : Type*} [Fintype M] (depth : M → ℕ)
    (D : ℕ) (hcap : ∀ i, depth i ≤ D) :
    (∑ i, depth i) ≤ Fintype.card M*D := by
  simpa using sum_le_sum (fun i (hi : i ∈ (univ : Finset M)) => hcap i)

theorem finite_state_count {T M : Type*} [Fintype T] [Fintype M] (D : ℕ) :
    Fintype.card (T × ((M → Fin (D+1)) × (M → Fin (2^D)))) =
      Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  simp [Fintype.card_prod,Fintype.card_fun]

theorem finite_visited_bound {T M : Type*} [Fintype T] [Fintype M] (D : ℕ)
    (visited : List (T × ((M → Fin (D+1)) × (M → Fin (2^D)))))
    (hvisited : visited.Nodup) :
    visited.length ≤ Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  classical
  have h := card_le_univ visited.toFinset
  rw [List.toFinset_card_of_nodup hvisited,finite_state_count] at h
  exact h

theorem global_epsilon_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    (incumbent ε : ℝ) (hε : 0 ≤ ε)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ incumbent+ε) :
    ∀ θ, L θ ≤ incumbent+ε := by
  intro θ
  rcases hcover θ with h | ⟨b,hb⟩
  · linarith
  · exact hb.trans (hstop b)

theorem relative_global_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    {incumbent ρ : ℝ} (hinc : 0 ≤ incumbent) (hρ : 0 ≤ ρ)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ (1+ρ)*incumbent) :
    ∀ θ, L θ ≤ (1+ρ)*incumbent := by
  have h := global_epsilon_certificate L U incumbent (ρ*incumbent)
    (mul_nonneg hρ hinc) hcover (fun b => by nlinarith [hstop b])
  intro θ
  nlinarith [h θ]

theorem relative_depth {C ρ initial : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hinit : 0 < initial) :
    ∃ D : ℕ, ∀ incumbent, initial ≤ incumbent → C/(2:ℝ)^(D+1) ≤ ρ*incumbent := by
  obtain ⟨D,hD⟩ := finite_dyadic_depth hC (mul_pos hρ hinit)
  exact ⟨D,fun incumbent hinc => hD.trans (mul_le_mul_of_nonneg_left hinc hρ.le)⟩

theorem relative_interval_ratio {upper incumbent ρ : ℝ} (hinc : 0 < incumbent)
    (hstop : upper ≤ (1+ρ)*incumbent) : upper/incumbent ≤ 1+ρ := by
  exact (div_le_iff₀ hinc).mpr hstop

end ClockSearch
