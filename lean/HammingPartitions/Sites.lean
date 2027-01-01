module

public import HammingPartitions.TreeModel

/-! Independent columns transfer a single-site conditional lower bound to
the spread bound for a pair of positions in the current word. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n e k r : ℕ}

private lemma iid_factor (q : Column n r → ℝ) (C : Alignment n k r → Prop)
    (D : Fin k → Column n r → Prop)
    (h : ∀ x, C x ↔ ∀ u, D u (fun i => x i u)) :
    mass (iid k q) C = ∏ u, mass q (D u) := by
  let f (u : Fin k) (y : Column n r) := if D u y then q y else 0
  calc
    mass (iid k q) C = ∑ y : Fin k → Column n r, ∏ u, f u (y u) := by
      refine Fintype.sum_equiv (Equiv.functionSwap (Fin n) (Fin k) (fun _ _ => Fin r))
        _ _ fun x => ?_
      change (if C x then ∏ u, q (fun i => x i u) else 0) =
        ∏ u, if D u (fun i => x i u) then q (fun i => x i u) else 0
      rw [Fintype.prod_ite_zero]
      by_cases hx : C x
      · rw [ite_eq_left hx, ite_eq_left ((h x).mp hx)]
      · rw [ite_eq_right hx, ite_eq_right (mt (h x).mpr hx)]
    _ = ∏ u, mass q (D u) := (Fintype.prod_sum f).symm

private lemma history_columns (order : Fin m → Fin n) (i : Fin m)
    (z : Alignment m k r) (x : Alignment n k r) :
    history order i.val z x ↔ ∀ u, past order i (fun j => z j u) (fun j => x j u) := by
  constructor
  · exact fun h u j hj => congrFun (h j hj) u
  · exact fun h j hj => funext fun u => h u j hj

private lemma outside_columns (s t : Fin k) (x w : Word k r) :
    outside s t x = outside s t w ↔ ∀ u, u ∉ ({s, t} : Finset (Fin k)) → x u = w u := by
  constructor
  · intro h u hu
    have he : ¬ (u = s ∨ u = t) := by simpa using hu
    simpa only [outside, ite_eq_right he, Option.some.injEq] using congrFun h u
  · intro h
    funext u
    by_cases he : u = s ∨ u = t
    · simp only [outside, ite_eq_left he]
    · simp only [outside, ite_eq_right he, h u (by simpa using he)]

private lemma iid_spread (q : Column n r → ℝ) (hq : law q)
    (order : Fin m → Fin n) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hf : freshLaw q order δ) : spread (iid k q) order (δ ^ 2) := by
  intro i z s t w
  let S : Finset (Fin k) := {s, t}
  let H (u : Fin k) := past order i (fun j => z j u)
  let D (u : Fin k) (y : Column n r) := H u y ∧ (u ∉ S → y (order i) = w u)
  let B (u : Fin k) (y : Column n r) := H u y ∧ y (order i) = w u
  rw [iid_factor q _ D (by
    intro x
    rw [history_columns order i, outside_columns, ← forall_and])]
  rw [iid_factor q _ B (by
    intro x
    rw [history_columns order i, funext_iff, ← forall_and])]
  let d (u : Fin k) := if u ∈ S then δ else 1
  have hd : δ ^ 2 ≤ ∏ u, d u := by
    unfold d
    rw [Fintype.prod_ite_mem S (fun _ => δ), Finset.prod_const]
    exact pow_le_pow_of_le_one hδ.le h1 (show S.card ≤ 2 from Finset.card_le_two)
  have hD (u) : 0 ≤ mass q (D u) :=
    Finset.sum_nonneg fun y _ => by split <;> [exact hq.1 y; exact le_rfl]
  apply (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun u _ => hD u)).trans
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun u _ => mul_nonneg ?_ (hD u)) ?_
  · unfold d
    split <;> [exact hδ.le; exact zero_le_one]
  · intro u _
    by_cases hu : u ∈ S
    · simpa [d, D, B, H, hu] using hf i (fun j => z j u) (w u)
    · simp [d, D, B, hu]

/-- From independent sites to conditional spread. Paper `lem:tree`. -/
theorem iid_experiment (q : Column n r → ℝ) (hq : law q) (hs : symmetric q)
    (k : ℕ) (order : Fin m → Fin n) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hf : freshLaw q order δ) :
    law (iid k q) ∧ orbitInvariant (iid k q) ∧ spread (iid k q) order (δ ^ 2) := by
  refine ⟨⟨fun x => Finset.prod_nonneg fun u _ => hq.1 _, ?_⟩, ?_,
    iid_spread q hq order δ hδ h1 hf⟩
  · simpa [mass, hq.2] using
      iid_factor q (fun _ : Alignment n k r => True) (fun _ _ => True) (by simp)
  · rintro x y ⟨π, σ, h⟩
    symm
    refine Fintype.prod_equiv π _ _ fun t => ?_
    have ht : (fun i => y i t) = σ t ∘ (fun i => x i (π t)) := funext fun i => h i t
    rw [ht, hs]

end HammingPartitions
