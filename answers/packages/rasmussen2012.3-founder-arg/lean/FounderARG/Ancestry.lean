module
public import FounderARG.Core

public section

namespace FounderARG

variable {p l : ℕ}

private theorem mass_perm {xs ys : List (Carrier p l)} (h : xs.Perm ys) :
    mass xs = mass ys :=
  show ((xs.map (fun x : Carrier p l => x.sites.card)).sum = _) from
    (h.map (fun x : Carrier p l => x.sites.card)).sum_eq

theorem ancestry_mass_bound {crossovers : Bool} {xs ys : List (Carrier p l)}
    (h : AncestryStep crossovers xs ys) : mass ys ≤ mass xs := by
  cases h with
  | merge _ e A B rest _ _ hx hy =>
      rw [mass_perm hx, mass_perm hy]
      have hs := Finset.card_union_le A B
      simp only [mass, List.map_cons, List.sum_cons]
      omega
  | split e A b rest _ _ _ _ hx hy =>
      rw [mass_perm hx, mass_perm hy]
      have hs : (leftPart A b).card + (rightPart A b).card = A.card := by
        simpa [leftPart, rightPart] using
          Finset.card_filter_add_card_filter_not (s := A) (p := fun i : Fin l => i.val < b)
      simp only [mass, List.map_cons, List.sum_cons]
      omega

private theorem visible_perm {xs ys : List (Carrier p l)} (h : xs.Perm ys)
    (site : Fin l) : visible xs site ↔ visible ys site := by
  unfold visible
  simp only [h.mem_iff]

private theorem visible_cons (a : Carrier p l) (xs : List (Carrier p l)) (site : Fin l) :
    visible (a :: xs) site ↔ site ∈ a.sites ∨ visible xs site := by
  unfold visible
  simp only [List.mem_cons]
  constructor
  · rintro ⟨b, rfl | hb, hs⟩
    · exact Or.inl hs
    · exact Or.inr ⟨b,hb,hs⟩
  · rintro (ha | ⟨b,hb,hs⟩)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨b, Or.inr hb, hs⟩

/-- The ancestral site union is invariant under crossover and merger events. -/
theorem ancestry_preserves_site_union {crossovers : Bool} {xs ys : List (Carrier p l)}
    (h : AncestryStep crossovers xs ys) (site : Fin l) :
    visible xs site ↔ visible ys site := by
  cases h with
  | merge _ e A B rest _ _ hx hy =>
      rw [visible_perm hx site, visible_perm hy site]
      simp [visible_cons, Finset.mem_union, or_assoc]
  | split e A b rest _ _ _ _ hx hy =>
      rw [visible_perm hx site, visible_perm hy site]
      by_cases hb : site.val < b
      · simp [visible_cons, leftPart, rightPart, hb, Nat.not_le_of_gt hb]
      · simp [visible_cons, leftPart, rightPart, hb, Nat.le_of_not_gt hb]

theorem kingman_merger_rate (xs : List (Carrier p l)) (e : Fin p) (rate : ℝ) :
    pairRate xs e rate = (Nat.choose (mergeable e xs) 2 : ℝ) * rate := by
  simp [pairRate, mergeable, List.length_sublistsLen]

theorem zero_crossover_full_masks {xs ys : List (Carrier p l)}
    (h : AncestryStep false xs ys) (hfull : ∀ x ∈ xs, x.sites = Finset.univ) :
    ys.length + 1 = xs.length ∧ ∀ y ∈ ys, y.sites = Finset.univ := by
  cases h with
  | merge _ e A B rest _ _ hx hy =>
      have ha := hfull ⟨e,A⟩ (hx.mem_iff.mpr (List.mem_cons_self ..))
      refine ⟨by simp [hx.length_eq, hy.length_eq, Nat.add_assoc], fun y hy' => ?_⟩
      rcases List.mem_cons.mp (hy.mem_iff.mp hy') with rfl | ht
      · change A ∪ B = Finset.univ
        change A = Finset.univ at ha
        simp [ha]
      · exact hfull y (hx.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))

end FounderARG
