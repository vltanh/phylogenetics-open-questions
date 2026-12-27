module

public import FixedLeafSymmetry.Code

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Pattern

variable {P Q H : Net n}

variable {r : ℕ} {I : Type*} {g : I → Tier n r}

local instance (priority := 10000) : Fintype Letter := Fintype.ofFinite _

def alphabet := Fintype.card Letter

theorem alphabet_pos : 0 < alphabet := Fintype.card_pos

theorem count (inj : Function.Injective g) (D : ∀ i, Pattern P (g i).rep)
    (k : ℕ) (T : Finset I) (U : Finset P.V)
    (inc : ∀ i ∈ T, U ⊆ (D i).site)
    (small : ∀ i ∈ T, (D i).site.card ≤ U.card + k)
    (known : ∀ i ∈ T, ∀ j ∈ T, ∀ u ∈ U, (D i).label u = (D j).label u)
    (start : U.Nonempty ∨ ∃ u, ∀ i ∈ T, u ∈ (D i).site) :
    T.card ≤ alphabet ^ k := by
  induction k generalizing T U with
  | zero =>
    rw [pow_zero, card_le_one]
    intro i hi j hj
    have he (t) (ht : t ∈ T) : (D t).site = U :=
      (eq_of_subset_of_card_le (inc t ht) (small t ht)).symm
    have hagree : agrees (D i) (D j) :=
      ⟨(he i hi).trans (he j hj).symm, fun x hx => known i hi j hj x (by rwa [← he i hi])⟩
    exact inj (Tier.eq_of_iso hagree.iso.some)
  | succ k ih =>
    by_cases stop : ∀ i ∈ T, (D i).site = U
    · exact (ih T U inc (by intro i hi; rw [stop i hi]; omega) known start).trans
        (Nat.pow_le_pow_right alphabet_pos (Nat.le_succ _))
    have next : ∃ v, v ∉ U ∧ ∀ i ∈ T, v ∈ (D i).site := by
      by_cases hn : U.Nonempty
      · push Not at stop
        obtain ⟨i, hi, he⟩ := stop
        obtain ⟨u, hu, v, hv, hv', hadj⟩ := (D i).connected U (inc i hi) hn he.symm
        have hs : v ∈ star P u := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hadj⟩)
        refine ⟨v, hv', fun j hj => ((D j).reveal hs).mp ?_⟩
        rw [← known i hi j hj u hu]
        exact ((D i).reveal hs).mpr hv
      obtain ⟨v, hv⟩ := start.resolve_left hn
      exact ⟨v, fun h => hn ⟨_, h⟩, hv⟩
    obtain ⟨v, hv, hit⟩ := next
    let f (i : I) := (D i).label v
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (by intro x _; exact mem_univ _),
      pow_succ', ← smul_eq_mul, alphabet, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro t _
    apply ih _ (insert v U)
    · intro i hi
      exact insert_subset (hit i (mem_filter.mp hi).1) (inc i (mem_filter.mp hi).1)
    · intro i hi
      rw [card_insert_of_notMem hv]
      have := small i (mem_filter.mp hi).1
      omega
    · intro i hi j hj x hx
      rcases mem_insert.mp hx with e|h
      · subst x
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      exact known _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 _ h
    exact .inl (insert_nonempty _ _)

def family (P : Net n) (r k : ℕ) : Finset (Tier n r) :=
  univ.filter fun i => ∃ d : Pattern P i.rep, d.site.card ≤ k

theorem count_family (P : Net n) (r k : ℕ) :
    (family P r k).card ≤ Fintype.card P.V * alphabet ^ k := by
  let T := family P r k
  have he (i : T) : ∃ d : Pattern P i.val.rep, d.site.card ≤ k := (mem_filter.mp i.property).2
  choose D small using he
  choose root hit using fun i => (D i).nonempty
  rw [← Fintype.card_coe, ← card_univ, card_eq_sum_card_fiberwise (f := root) (t := univ)
    (by intro x _; exact mem_univ _), ← smul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro u _
  refine count (g := fun i : T => i.val) Subtype.val_injective D k _ ∅
    (fun _ _ => empty_subset _) (fun i _ => by simpa using small i)
    (fun _ _ _ _ _ h => by simp at h) (.inr ⟨u, ?_⟩)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact hit i

end Pattern

end Net

def codingBase := Net.Pattern.alphabet ^ 2

theorem codingBase_pos : 0 < codingBase := pow_pos Net.Pattern.alphabet_pos _

/-- A symmetric class is covered by a connected decoration of a smaller class. -/
theorem covered {r : ℕ} (x : Tier n r) (h : x.rep.Symmetric) :
    ∃ j ∈ range (r - 1), ∃ p : Tier n j,
      x ∈ Net.Pattern.family p.rep r (2 * (r - j)) := by
  obtain ⟨s⟩ := Net.swap_exists h
  have hs := s.size
  rw [x.rep_rank] at hs
  let p := Tier.ofNet s.fold rfl
  obtain ⟨e⟩ := Tier.rep_iso s.fold rfl
  refine ⟨s.fold.rank, mem_range.mpr (by omega), p,
    mem_filter.mpr ⟨mem_univ _, s.pattern.rebase e, ?_⟩⟩
  change (s.region.image e.f).card ≤ _
  exact card_image_le.trans hs.2

/-- The bound includes all vertex symmetries and all parallel pairs in the smaller tier. -/
theorem coding_bound (n r : ℕ) :
    moved n r ≤ ∑ j ∈ range (r - 1),
      (2 * (n + j)) * codingBase ^ (r - j) * total n j := by
  let L (j : ℕ) := univ.biUnion fun p : Tier n j => Net.Pattern.family p.rep r (2 * (r - j))
  have inc : (univ.filter fun x : Tier n r => x.rep.Symmetric) ⊆ (range (r - 1)).biUnion L := by
    intro x hx
    obtain ⟨j, hj, p, hp⟩ := covered x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨p, mem_univ _, hp⟩⟩
  rw [moved_eq]
  refine (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  rw [mul_comm, total_eq, ← card_univ]
  apply card_biUnion_le_card_mul
  intro p _
  have h := Net.Pattern.count_family p.rep r (2 * (r - j))
  rwa [p.rep.sizes.1, p.rep_rank, pow_mul] at h

/-- `lem:fold` -/
theorem Proof.folding :
    ∃ C : ℕ, 0 < C ∧ ∀ n r : ℕ, moved n r ≤ ∑ j ∈ range (r - 1),
      (2 * (n + j)) * C ^ (r - j) * total n j :=
  ⟨codingBase, codingBase_pos, coding_bound⟩

def growthBase := folding.choose

theorem growthBase_pos : 0 < growthBase := folding.choose_spec.1

theorem fold_bound (n r : ℕ) :
    moved n r ≤ ∑ j ∈ range (r - 1),
      (2 * (n + j)) * growthBase ^ (r - j) * total n j := folding.choose_spec.2 n r

end
end FixedLeafSymmetry
