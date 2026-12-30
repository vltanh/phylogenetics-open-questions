module

public import PairedMarkers.Root
public import PairedMarkers.MarkerDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {d n : ℕ}

theorem segment_count (d : ℕ) : Fintype.card (Segment d) = 3^d - 1 := by
  unfold Segment
  rw [Fintype.card_subtype_compl (fun x => x = fun _ => none),Fintype.card_subtype_eq]
  simp [Fintype.card_option]

theorem block_state_count (n : ℕ) (R : BlockRates d) (seen : Fin d → Bool) :
    Nat.card (Legal n (block R) seen) ≤ (n+1)^(3^d-1) := by
  have h : Nat.card (Box (Segment d) n) = (n+1)^(3^d-1) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,segment_count,Fintype.card_fin]
  rw [←h]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem combine_specification (a b c : Segment d) :
    combineSegments a b = some c ↔
    (∀ s, conflict (a.val s) (b.val s) = false) ∧
    ∀ s, c.val s = (a.val s).or (b.val s) := by
  unfold combineSegments
  dsimp only
  split
  · rename_i h
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨h,fun _ => rfl⟩
    intro h'
    exact congrArg some (Subtype.ext (funext fun s => (h'.2 s).symm))
  · rename_i h
    simp [h]

private theorem symmetric (a b : Segment d) :
    combineSegments a b = combineSegments b a := by
  have iff (x y z : Segment d) (h : combineSegments x y = some z) :
      combineSegments y x = some z := by
    obtain ⟨hc,ho⟩ := (combine_specification x y z).mp h
    rw [combine_specification]
    constructor
    · intro s
      have hh := hc s
      revert hh
      cases (x.val s) <;> cases (y.val s) <;> simp [conflict]
      exact Eq.symm
    intro s
    rw [ho]
    have hh := hc s
    revert hh
    cases (x.val s) <;> cases (y.val s) <;> simp [conflict]
  cases e : combineSegments a b with
  | none =>
    cases f : combineSegments b a with
    | none => rfl
    | some c => exact e.symm.trans (iff b a c f)
  | some c => exact (iff a b c e).symm

theorem weight_positive (R : BlockRates d) (hR : R.Valid) (i : Fin d) (x : Bool) :
    0 < R.weight i x :=
  lt_of_lt_of_le zero_lt_one (hR.2.2.2 i x)

theorem norm_positive (R : BlockRates d) (hR : R.Valid) (i : Fin d) : 0 < normAt R i :=
  add_pos (weight_positive R hR i _) (weight_positive R hR i _)

theorem survival_bounds (R : BlockRates d) (hR : R.Valid) (a b : Segment d) :
    0 < survival R a b ∧ survival R a b ≤ 1 := by
  have ok (i : Fin d) (x y : Option Bool) :
      0 < surviveAt R i x y ∧ surviveAt R i x y ≤ 1 := by
    cases x <;> cases y <;> simp only [surviveAt] <;> try exact ⟨zero_lt_one,le_rfl⟩
    split
    · exact ⟨inv_pos.mpr (weight_positive R hR i _),inv_le_one_of_one_le₀ (hR.2.2.2 _ _)⟩
    exact ⟨zero_lt_one,le_rfl⟩
  exact ⟨prod_pos (fun i _ => (ok i (a.val i) (b.val i)).1),
    prod_le_one₀ (fun i _ => (ok i (a.val i) (b.val i)).1.le)
      (fun i _ => (ok i (a.val i) (b.val i)).2)⟩

theorem survival_symm (R : BlockRates d) (a b : Segment d) :
    survival R a b = survival R b a := by
  unfold survival
  apply prod_congr rfl
  intro i _
  cases (a.val i) with
  | none => cases (b.val i) <;> rfl
  | some x =>
    cases (b.val i) with
    | none => rfl
    | some y => cases x <;> cases y <;> rfl

theorem block_valid (R : BlockRates d) (hR : R.Valid) : (block R).Valid := by
  refine ⟨hR.1,?_,symmetric,?_,survival_symm R,survival_bounds R hR⟩
  · intro x y a
    change 0 ≤ localIntensity R x y a
    cases y with
    | none => exact le_rfl
    | some z =>
      simp only [localIntensity]
      apply sum_nonneg
      intro i _
      apply add_nonneg
      · split
        · unfold flipSpeed
          cases (a.val i)
          · exact le_rfl
          exact mul_nonneg (hR.2.2.1 i)
            (div_nonneg (weight_positive R hR i _).le (norm_positive R hR i).le)
        exact le_rfl
      split <;> first | exact hR.2.1 i | exact le_rfl
  intro a b c h s
  have h' := ((combine_specification a b c).mp h).2 s
  simp [block,h',Option.isSome_or]

theorem root_bounds {K S : Type} [Fintype K] [DecidableEq K]
    {M : Model S K} (hM : M.Valid) (seen : S → Bool) (b : ℝ) (hb : 0 ≤ b)
    (h : Legal n M seen → ℝ) (hh : Harmonic M seen b h) :
    ∀ x, 0 ≤ h x ∧ h x ≤ b := by
  classical
  let _ := Fintype.ofFinite (Legal n M seen)
  let Q := fun x y : Legal n M seen => rateMatrix M x.val y.val
  let T := fun x : Legal n M seen => Stop M seen x.val
  let rank := fun x : Legal n M seen => ∑ i, multisetOf x.val i
  have off : ∀ x y, x ≠ y → 0 ≤ Q x y := by
    intro x y ne
    have e : x.val ≠ y.val := fun q => ne (Subtype.ext q)
    unfold Q
    rw [rateMatrix,ite_eq_right e]
    exact intensity_nonneg hM _ _
  have row : ∀ x, ∑ y, Q x y ≤ 0 := fun x =>
    (row_deficit hM seen x).trans (neg_nonpos.mpr (intensity_nonneg hM _ _))
  have desc : ∀ x, ¬T x → (∑ y, Q x y) < 0 ∨ ∃ y, rank y < rank x ∧ 0 < Q x y := by
    intro x nt
    rcases root_progress hM seen x nt with h|h
    · exact Or.inl ((row_deficit hM seen x).trans_lt (neg_neg_of_pos h))
    exact Or.inr h
  have hh' (x) : if T x then h x = b else ∑ y, Q x y * h y = 0 := hh x
  have bd (x) (hx : T x) : h x = b := by
    simpa only [ite_eq_left hx] using hh' x
  have z (x) (hx : ¬T x) : ∑ y, Q x y * h y = 0 := by
    simpa only [ite_eq_right hx] using hh' x
  have pos := maximum_principle Q T rank off row desc 0 le_rfl (fun x => -h x)
    (fun x hx => by simp [bd x hx,hb])
    (fun x hx => by simp [mul_neg,sum_neg_distrib,z x hx])
  exact fun x => ⟨neg_nonpos.mp (pos x),
    maximum_principle Q T rank off row desc b hb h
      (fun x hx => (bd x hx).le) (fun x hx => (z x hx).ge) x⟩

theorem block_solution (n : ℕ) (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) :
    (∃! h, Harmonic (n := n) (block R) seen (boundaryWeight R seen) h) ∧
    ∀ h : Legal n (block R) seen → ℝ, Harmonic (block R) seen (boundaryWeight R seen) h →
       ∀ x, 0 ≤ h x ∧ h x ≤ boundaryWeight R seen := by
  have hv := block_valid R hR
  have hb : 0 ≤ boundaryWeight R seen := by
    unfold boundaryWeight
    exact prod_nonneg (fun i _ => by split; exact (inv_pos.mpr (norm_positive R hR i)).le; exact zero_le_one)
  exact ⟨unique_harmonic hv seen _,root_bounds hv seen _ hb⟩

end PairedMarkers.Proof
