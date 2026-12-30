module

public import LocusQuartets.KingmanDaughter
public import LocusQuartets.RootReplay

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- Insert the genealogies below the root at their ancestral lineage. -/
def decorate (d : ℕ → Tree) : Tree → Tree
  | .leaf i => d i
  | .join l r => orderedJoin (decorate d l) (decorate d r)

variable {p q : Pattern} {φ : ℕ → ℕ} {m : ℕ} {t : Tree}

theorem decorate_refines (d : ℕ → Tree) (ht : t.On m)
    (h : ∀ i ∈ lineages m, (d (2^i)).mask = φ (2^i) ∧ colors p (2^i) ≤ 2) :
    Refines p φ t (decorate d t) := by
  induction ht with
  | leaf m hm =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hm
    have he : m = 2^i := lineages.injective (by rw [hi]; simp [lineages])
    subst m
    obtain ⟨hd,hc⟩ := h i (by simp [lineages])
    exact .leaf hd hc
  | join _ _ hu _ _ hl hr =>
    rw [← hu] at h
    have he := Refines.join (hl fun i hi => h i (Finset.mem_union_left _ hi))
      (hr fun i hi => h i (Finset.mem_union_right _ hi))
    rw [decorate, orderedJoin]
    split
    · exact he
    · exact .swap he

/-- The distribution of a contrast conditional on the descendant genealogies
does not depend on their internal resolutions. -/
theorem ranked_decorated (h : Descendants p q φ) (hm : 0 < m)
    (d : ℕ → Tree) (hd : ∀ i ∈ lineages m,
      (d (2^i)).mask = φ (2^i) ∧ colors p (2^i) ≤ 2)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (outcome q agg a b f ∘ decorate d) (initial m)) (size m) [] =
      rootTest p m agg a b f := by
  rw [ranked_initial, pairEval_initial _ _ hm, rootTest]
  congr 2
  apply List.map_congr_left
  intro t ht
  have hr := decorate_refines d (shape_on (List.mem_map_of_mem (f := Prod.snd) ht)) hd
  simp only [Function.comp_def, outcome, hr.score h]

private theorem bit_index {i : ℕ} (hm : m < 256) (hi : i ∈ lineages m) : i < 8 := by
  have hpow := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr ((mem_lineages _ _).mp hi))
  by_contra! h
  have hle : 256 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  omega

theorem ranked_doubles_decorated (x y : Bool) (d : ℕ → Tree)
    (hd : ∀ i ∈ lineages (mask x y), (d (2^i)).mask = doublesDesc x y (2^i))
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (outcome doubles agg a b f ∘ decorate d) (initial (mask x y)))
      (size (mask x y)) [] = rootTest doubles (mask x y) agg a b f := by
  refine ranked_decorated (doubles_descendants x y) (by cases x <;> cases y <;> decide)
    d (fun i hi => ⟨hd _ hi, ?_⟩) agg a b f
  have := bit_index (by cases x <;> cases y <;> decide : mask x y < 256) hi
  interval_cases i <;> decide

theorem ranked_central_decorated (extra : Bool) (d : ℕ → Tree)
    (hd : ∀ i ∈ lineages (centralMask extra), (d (2^i)).mask = centralDesc extra (2^i))
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (outcome centralCopies agg a b f ∘ decorate d) (initial (centralMask extra)))
      (size (centralMask extra)) [] = rootTest central (centralMask extra) agg a b f := by
  refine ranked_decorated (central_descendants extra) (by cases extra <;> decide)
    d (fun i hi => ⟨hd _ hi, ?_⟩) agg a b f
  have := bit_index (by cases extra <;> decide : centralMask extra < 256) hi
  interval_cases i <;> decide

end LocusQuartets.Kingman
