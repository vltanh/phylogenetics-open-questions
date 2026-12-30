module

public import StarMoments.LayerFamily
public import StarMoments.ThroughRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem distinguish_count {R U C : Subsets n} {h : ℕ}
    {p : (Subsets n → Fin n) → Profile n} (hu : Disjoint R U)
    (hc : C ⊆ R) (hC : C.Nonempty) (hp : distinguishes R U C 0 h p) :
    C.card ^ (U.card.choose h) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  obtain ⟨j,hj⟩ := hC
  let B := U.powersetCard h
  let F := ↥B → ↥C
  let encode (f : F) (T : Subsets n) := if hT : T ∈ B then (f ⟨T,hT⟩).val else j
  have he (f : F) (T) : encode f T ∈ C := by
    unfold encode
    split
    · exact Subtype.property _
    exact hj
  have hs (f : F) := start_row (hp.1 (encode f) (he f)) hu ⟨j,hc hj⟩
  choose q hq hzero hpos hsup using hs
  let key (f : F) : ↥((fullRows n).filter (fun q => q ∅ = 0)) :=
    ⟨q f,Finset.mem_filter.mpr ⟨hq f,hzero f⟩⟩
  have hi : Function.Injective key := by
    intro f g hfg
    have heq : q f = q g := congrArg Subtype.val hfg
    have hb := ((full_rows_iff _).mp (hq f)).1
    have hr : parityRows (q f) := by
      intro A hA
      exact hb.2.2 _ (List.mem_map.mpr ⟨A,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩),rfl⟩)
    have hh : hitsLayer R U 0 (q f) := by
      intro T ht
      simp only [Finset.powersetCard_zero,Finset.mem_singleton] at ht
      simpa only [ht,Finset.union_empty] using hpos f
    have hw := hp.2 (encode f) (encode g) (he f) (he g) _ hb.1 hr (hsup f)
      (show supportedOn (R ∪ U) (q f) (p (encode g)) by rw [heq]; exact hsup g) hh
    funext T
    apply Subtype.ext
    simpa only [encode,dite_eq_left T.property] using hw T.val T.property
  have hcard := Fintype.card_le_of_injective key hi
  simpa only [F,B,Fintype.card_fun,Fintype.card_coe,Finset.card_powersetCard] using hcard

/-- `thm:subsetcount` Functions on fixed-size free subsets inject into the facets passing through the uniform endpoint. -/
theorem subset_row_count (s l : ℕ) (hs : Even s) (hl : l < s) (hn : s ≤ n) :
    (s-l) ^ ((n-s).choose (3*(l+1))) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  obtain ⟨R,_,hr⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin n)))
    (show s ≤ Finset.univ.card by simpa using hn)
  obtain ⟨C,hC,hcard⟩ := Finset.exists_subset_card_eq (s:=R) (show s-l ≤ R.card by omega)
  have hu : Disjoint R Rᶜ := disjoint_compl_right
  obtain ⟨p,hp⟩ := row_family l hu (k:=0) (by simpa [hr] using hs) hC (by omega)
  have h := distinguish_count hu hC (Finset.card_pos.mp (by omega)) hp
  simpa [hcard,Finset.card_compl,hr] using h

/-- `cor:growth` The central binomial coefficient is at least the integer part of the mean coefficient. -/
theorem central_bound (d : ℕ) :
    2^(6*d) / (6*d+1) ≤ (6*d).choose (3*d) := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hs : 2^(6*d) ≤ (6*d+1)*(6*d).choose (3*d) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _i ∈ Finset.range (6*d+1), (6*d).choose (3*d) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [show 6*d/2 = 3*d by omega] using Nat.choose_le_middle i (6*d)
      _ = _ := by simp [Finset.sum_const]
  rw [Nat.succ_mul ((6*d).choose (3*d)),Nat.mul_comm ((6*d).choose (3*d))]
  omega

/-- `cor:growth` The count of facets through the uniform endpoint has a doubly exponential lower bound. -/
theorem double_exponential_rows (d : ℕ) (hd : 0 < d) (hn : 7*d+2 ≤ n) :
    2 ^ ((6*d).choose (3*d)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  let s := 2 * ((d+2)/2)
  have h1 : d+1 ≤ s := by unfold s; omega
  have h2 : s ≤ d+2 := by unfold s; omega
  have he : Even s := by rw [Nat.even_iff]; unfold s; omega
  apply le_trans _ (subset_row_count s (d-1) he (by omega) (by omega))
  rw [Nat.sub_add_cancel hd]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.choose_le_choose (3*d)
    (show 6*d ≤ n-s by omega))).trans (Nat.pow_le_pow_left (by omega) _)

/-- `cor:growth` Direct halfspace descriptions on normalized Fourier profiles require doubly exponentially many tests. -/
theorem double_exponential_profile_count {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T :=
  (double_exponential_rows d hd hn).trans (through_profile_count (by omega) c b hdesc)

/-- `cor:growth` The doubly exponential lower bound holds on strictly positive site laws. -/
theorem double_exponential_positive_count {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T :=
  (double_exponential_rows d hd hn).trans (through_origin_count (by omega) c b hdesc)

end StarMoments
