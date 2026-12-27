module

public import BlobIsomorphism.PairDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

private theorem compose_keep {A : Type} {M : Bool → Bool → A} {a b c d : Bool}
    (h : Keeps M a b) (k : Keeps M c d) : Keeps M (a ^^ c) (b ^^ d) := by
  intro x y
  exact (h x y).trans (by simpa only [Bool.xor_assoc] using k (x ^^ a) (y ^^ b))

theorem matrix_constraints {A : Type} (M : Bool → Bool → A) (a b : Bool) :
    Keeps M a b ↔
    ((∀ x y, Keeps M x y → x = false) → a = false) ∧
    ((∀ x y, Keeps M x y → y = false) → b = false) ∧
    ((∀ x y, Keeps M x y → x = y) → a = b) := by
  constructor
  · exact fun h => ⟨fun k => k _ _ h, fun k => k _ _ h, fun k => k _ _ h⟩
  rintro ⟨r,c,e⟩
  by_contra no
  cases a <;> cases b
  · exact no (by intro x y; simp)
  · by_cases h : Keeps M true true
    · exact (by decide : true ≠ false) (e (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (no (compose_keep h k)).elim)).symm
    · exact (by decide : true ≠ false) (c (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (h k).elim))
  · by_cases h : Keeps M true true
    · exact (by decide : true ≠ false) (e (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (no (compose_keep h k)).elim))
    · exact (by decide : true ≠ false) (r (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (h k).elim))
  · by_cases h : Keeps M true false
    · exact (by decide : true ≠ false) (c (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (no (compose_keep h k)).elim))
    · exact (by decide : true ≠ false) (r (by
        intro x y k
        cases x <;> cases y <;> first | rfl | exact (no k).elim | exact (h k).elim))

private theorem translated {I A : Type} {pin : I → Prop} {L R : BlockArray I A} {f : I → Bool}
    (h : Fits pin L R f) (d : I → Bool) :
    Fits pin L R (fun i => d i ^^ f i) ↔ Fits pin L L d := by
  unfold Fits
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => ?_) ?_
  · simp [h.1 i hi]
  · apply forall_congr'; intro i
    apply forall_congr'; intro j
    apply forall_congr'; intro x
    apply forall_congr'; intro y
    rw [h.2 i j (x ^^ d i) (y ^^ d j)]
    simp only [Bool.xor_assoc]

theorem ties_characterize {I A : Type} (pin : I → Prop) (L : BlockArray I A)
    (d : I → Bool) :
    Fits pin L L d ↔ ∀ u v, Relation.EqvGen (Tie pin L) u v → ground d u = ground d v := by
  constructor
  · intro h u v huv
    induction huv with
    | rel _ _ e =>
      cases e with
      | locked i hi => exact h.1 i hi
      | row i j k | col i j k | linked i j k => exact k _ _ (h.2 i j)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih kh => exact ih.trans kh
  · intro h
    have edge : ∀ u v, Tie pin L u v → ground d u = ground d v :=
      fun u v e => h _ _ (.rel u v e)
    refine ⟨fun i hi => edge _ _ (.locked i hi), ?_⟩
    intro i j
    exact (matrix_constraints (L i j) (d i) (d j)).2
      ⟨fun k => edge _ _ (.row i j k), fun k => edge _ _ (.col i j k),
       fun k => edge _ _ (.linked i j k)⟩


theorem pair_count {I A K : Type} [Fintype I] [Fintype K]
    (pin : I → Prop) (L R : BlockArray I A)
    (part : Option I → Option K) (onto : Function.Surjective part) (base : part none = none)
    (correct : ∀ u v, part u = part v ↔ Relation.EqvGen (Tie pin L) u v)
    (f : I → Bool) (hf : Fits pin L R f) :
    Nat.card {s : I → Bool // Fits pin L R s} = 2 ^ Fintype.card K := by
  classical
  let lift : (K → Bool) → I → Bool := fun g i => ground g (part (some i))
  have atPoint (g : K → Bool) (u : Option I) : ground (lift g) u = ground g (part u) := by
    cases u with
    | none => rw [base]; rfl
    | some => rfl
  have okay (g : K → Bool) : Fits pin L L (lift g) := by
    rw [ties_characterize]
    intro u v e
    rw [atPoint, atPoint, (correct _ _).mpr e]
  let extend : (K → Bool) → {s : I → Bool // Fits pin L R s} := fun g =>
    ⟨fun i => lift g i ^^ f i, (translated hf (lift g)).2 (okay g)⟩
  have inj : Function.Injective extend := by
    intro g h e
    have eq : lift g = lift h := by
      funext i
      have a : (lift g i ^^ f i) = (lift h i ^^ f i) := congrFun (congrArg Subtype.val e) i
      simpa using congrArg (fun x => x ^^ f i) a
    funext k
    obtain ⟨u,hu⟩ := onto (some k)
    change ground g (some k) = ground h (some k)
    rw [← hu, ← atPoint, ← atPoint, eq]
  have surj : Function.Surjective extend := by
    rintro ⟨s,hs⟩
    let d : I → Bool := fun i => s i ^^ f i
    have valid : Fits pin L L d := by
      apply (translated hf d).mp
      simpa [d] using hs
    choose rep hr using onto
    let g : K → Bool := fun k => ground d (rep (some k))
    have eq : lift g = d := by
      funext i
      change ground g (part (some i)) = ground d (some i)
      have constant := (ties_characterize pin L d).mp valid
      cases h : part (some i) with
      | none => exact constant none _ ((correct _ _).mp (base.trans h.symm))
      | some k => exact constant _ _ ((correct _ _).mp ((hr (some k)).trans h.symm))
    refine ⟨g, Subtype.ext ?_⟩
    change (fun i => lift g i ^^ f i) = s
    rw [eq]
    funext i
    simp [d]
  rw [← Nat.card_congr (Equiv.ofBijective extend ⟨inj,surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]


theorem exposed_cell (w d x y : ℕ) (wide : 3 ≤ w) (positive : 0 < d)
    (edges : w * d = x + y) (bound : x + y ≤ 5) :
    d = 1 ∧ (x = y → 4 ≤ w) := by
  have hw := Nat.mul_le_mul_right d wide
  have hd : d = 1 := by omega
  rw [hd, Nat.mul_one] at edges
  exact ⟨hd, by omega⟩

private theorem more_cap (w : ℕ) : searchCap w < searchCap (w + 1) := by
  unfold searchCap
  have hp : 0 < 2 ^ (w / 4) := Nat.pow_pos (by decide)
  by_cases h : w % 4 = 3
  · rw [show (w + 1) / 4 = w / 4 + 1 by omega, Nat.pow_succ,
        show (w + 1) % 4 = 0 by omega, h]
    omega
  · rw [show (w + 1) / 4 = w / 4 by omega]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp

private theorem double_cap (w : ℕ) : searchCap (w + 4) = 2 * searchCap w := by
  unfold searchCap
  rw [show (w + 4) / 4 = w / 4 + 1 by omega, Nat.pow_succ,
      show (w + 4) % 4 = w % 4 by omega, ← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem tree_budget (w nodes : ℕ) (run : SearchCost w nodes) :
    nodes < searchCap w ∧ searchCap w ≤ 7 * 2 ^ (w / 4) := by
  have mono : StrictMono searchCap := strictMono_nat_of_lt_succ more_cap
  refine ⟨?_, Nat.mul_le_mul_right _ (show w % 4 + 4 ≤ 7 by omega)⟩
  induction run with
  | leaf k => exact lt_of_lt_of_le (show 1 < searchCap 0 by decide) (mono.monotone (Nat.zero_le k))
  | forced hv _ ih => have := mono hv; omega
  | branch hv hu _ _ ih jh =>
    have a := mono.monotone hv
    have b := mono.monotone hu
    rw [double_cap] at a b
    omega

end BlobIsomorphismProof
