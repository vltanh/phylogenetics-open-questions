module

public import StarMoments.MarkedRows
public import StarMoments.Shells
public import StarMoments.Oscillation

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

variable {R T : Subsets n} {s : ℕ → ℝ} {a b : Subsets n → Fin n} {k : ℕ} {q : Profile n}

theorem mark_visible (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (hc : T.card = k+1) (X : Subsets n) (hx : X ⊆ R ∪ T)
    (hr : ¬ R ⊆ X) (hp : 0 < marked R s k a X) :
    R.erase (a T) ⊆ X := by
  have hu : Rᶜ ∩ X ⊆ T := by
    intro i hi
    obtain ⟨hu,hx'⟩ := Finset.mem_inter.mp hi
    exact (Finset.mem_union.mp (hx hx')).resolve_left (Finset.mem_compl.mp hu)
  have he : Rᶜ ∩ X = T := by
    apply Finset.eq_of_subset_of_card_le hu
    by_contra! hl
    have hz := ht.2.2.1 X (hl.trans_eq hc)
    simp [marked,radial,level,hz,hr] at hp
  have hz := ht.2.2.2 X (by rw [he,hc])
  rw [he] at hz
  by_contra h
  rw [ite_eq_right h] at hz
  simp [marked,radial,level,hz,hr] at hp

theorem missing_core (hta : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (htb : tipLayer R Rᶜ (k+1) b (lastRow R Rᶜ (k+1) b))
    (hc : T.card = k+1) (hd : a T ≠ b T) (h0 : ∀ X, 0 ≤ q X)
    (hsa : supportedOn (R ∪ Rᶜ) q (marked R s k a))
    (hsb : supportedOn (R ∪ Rᶜ) q (marked R s k b)) :
    ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0 := by
  intro X hx hr
  apply le_antisymm _ (h0 X)
  by_contra! hp
  have hu : X ⊆ R ∪ Rᶜ := by simp
  have ha := mark_visible hta hc X hx hr (hsa X hu hp)
  have hb := mark_visible htb hc X hx hr (hsb X hu hp)
  apply hr
  intro i hi
  by_cases hai : i = a T
  · exact hb (Finset.mem_erase.mpr ⟨hai ▸ hd,hi⟩)
  exact ha (Finset.mem_erase.mpr ⟨hai,hi⟩)
theorem dropped_shell (ht : tipLayer R Rᶜ (k+1) a (lastRow R Rᶜ (k+1) a))
    (hc : T.card = k+1) (hd : Disjoint R T)
    (h0 : ∀ X, 0 ≤ q X) (hsa : supportedOn (R ∪ Rᶜ) q (marked R s k a))
    {j : ℕ} (hj : j ≤ T.card) (hz : j = k ∨ s j = 0) :
    shellMean T (fun X => q (R ∪ X)) j = 0 := by
  unfold shellMean
  rw [Finset.sum_eq_zero,zero_div]
  intro V hv
  obtain ⟨hV,hj'⟩ := Finset.mem_powersetCard.mp hv
  have hr : R ⊆ R ∪ V := Finset.subset_union_left
  have he : ((R ∪ V) \ R).card = j := by
    rw [Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hV hd),hj']
  apply le_antisymm _ (h0 _)
  by_contra! hp
  have ha := hsa (R ∪ V) (by simp) hp
  rcases lt_trichotomy j k with h|h|h
  · have hs' := hz.resolve_left h.ne
    rw [mark_before ht _ (he.trans_lt h),radial,ite_eq_left hr,he,hs'] at ha
    exact lt_irrefl _ ha
  · exact ha.ne' (mark_zero ht _ (he.trans h))
  have hh : j = k+1 := by omega
  exact ha.ne' (mark_cancel ht (by rw [← hh]; exact hz.resolve_left h.ne') _ hr (he.trans hh))

/-- `lem:markedforce` A common subrow positive at the core would force equality of the marked deletions at every prescribed subset. -/
theorem marked_family (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) : distinguishes R Rᶜ R 0 (4*j+3) (marked R s (4*j+2)) := by
  refine ⟨fun _ ha => marked_layer hr hs j ha, ?_⟩
  intro a b ha hb q h0 hq hsa hsb hhit T hT
  by_contra hab
  obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp hT
  have hd := Finset.disjoint_of_subset_right ht (disjoint_compl_right (a:=R))
  have he : Even (4*j) := by rw [Nat.even_iff]; omega
  have hta := terminal_layer (disjoint_compl_right (a:=R)) (hr.add he) a ha
  have htb := terminal_layer (disjoint_compl_right (a:=R)) (hr.add he) b hb
  have hv := missing_core hta htb hc hab h0 hsa hsb
  have hw := shell_balance_core hr hd hv hq
  have hz := fun i hi => dropped_shell hta hc hd h0 hsa (j:=i) hi
  have ho : ¬ Even T.card := by rw [Nat.even_iff]; omega
  have hp := forced_shells hs ho hw (fun i hi hh => hz i hi (Or.inr hh)) (4*j+2)
    (by omega)
  have hqR : 0 < q R := by simpa using hhit ∅ (by simp)
  rw [hz (4*j+2) (by omega) (Or.inl rfl)] at hp
  have hw0 : shellMean T (fun X => q (R ∪ X)) 0 = q R := by simp [shellMean]
  rw [hw0] at hp
  exact (mul_pos hqR (hs.2.2.2.2.2.1 j)).ne hp

end StarMoments
