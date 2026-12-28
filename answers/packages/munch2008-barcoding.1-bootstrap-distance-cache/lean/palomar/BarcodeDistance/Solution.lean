import BarcodeDistance.Defs

open scoped BigOperators

namespace BarcodeDistanceChallenge

open BarcodeDistance

variable {n L B : ℕ}

theorem counts_eq (x y : Row L) (sites : List (Fin L)) (s : Stat) :
    raw x y sites s = weighted x y (fun i => sites.count i) s := by
  induction sites with
  | nil => simp [raw, weighted]
  | cons a sites ih =>
    change siteStat (x a) (y a) s + raw x y sites s = _
    rw [ih]
    simp [weighted, List.count_cons, add_mul, ite_mul, Finset.sum_add_distrib, add_comm]

theorem count_classes (x y : Row L) (w : Fin L → ℕ) :
    weighted x y w 1 + weighted x y w 2 ≤ weighted x y w 0 := by
  have one (left right : Base) : siteStat left right 1 + siteStat left right 2 ≤ siteStat left right 0 := by
    cases left <;> cases right <;> norm_num [siteStat, comparable, transition]
  unfold weighted
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (one (x i) (y i))

theorem identical_row_cache (rows : Fin n → Row L) (w : Fin L → ℕ)
    (i j k : Fin n) (h : rows i = rows j) (s : Stat) :
    weighted (rows i) (rows k) w s =
      weighted (rows j) (rows k) w s := by
  rw [h]

theorem reference_subtable (rows : Fin n → Row L) (query : Row L)
    (w : Fin L → ℕ) (i j : Fin n) (s : Stat) :
    cached rows query w (.inl i) (.inl j) s = weighted (rows i) (rows j) w s := by
  rfl

theorem query_subtable (rows : Fin n → Row L) (query : Row L)
    (w : Fin L → ℕ) (i : Fin n) (s : Stat) :
    cached rows query w (.inl i) (.inr ()) s = weighted (rows i) query w s := by
  rfl

theorem single_cut_identity (e q : Edge n) :
    separate e q = together e q + (if e = q then 2 else 0) := by
  rcases e with ⟨⟨i,j⟩,hij⟩
  rcases q with ⟨⟨a,b⟩,hab⟩
  change i < j at hij
  change a < b at hab
  simp only [separate,together,edgeCut,Finset.mem_insert,Finset.mem_singleton,
    Subtype.mk.injEq,Prod.mk.injEq]
  split_ifs <;> omega

theorem independent_bits (hB : 0 < B) :
    Function.Injective (block (B := B) (n := n)) := by
  have expand (x : Fin B → Edge n → Bool) (b : Fin B) (q : Edge n) :
      block x b q = B * ((∑ e : Edge n, together e q) + if x b q then 2 else 0) := by
    have localTerm (e : Edge n) :
        (if x b e then separate e q else together e q) =
        together e q + if e = q then (if x b q then 2 else 0) else 0 := by
      rw [single_cut_identity]
      by_cases h : e = q
      · subst e
        cases x b q <;> simp
      · simp [h]
    unfold block
    simp_rw [localTerm]
    rw [Finset.sum_add_distrib]
    simp
  intro x y same
  funext b q
  have h := congrFun (congrFun same b) q
  rw [expand, expand] at h
  have eq := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hB h)
  cases hx : x b q <;> cases hy : y b q <;> simp [hx,hy] at eq ⊢


theorem fixed_width_lower_bound (hB : 0 < B) (width : ℕ)
    (encode : (Fin B → Edge n → Bool) → Fin width → Bool)
    (decode : (Fin width → Bool) → Fin B → Edge n → ℕ)
    (correct : ∀ bits, decode (encode bits) = block bits) :
    B * n.choose 2 ≤ width := by
  have edgeCard : Fintype.card (Edge n) = n.choose 2 := by
    let equiv : Edge n ≃ (Σ j : Fin n, Fin j.val) :=
      { toFun := fun e => ⟨e.val.2, ⟨e.val.1.val,e.property⟩⟩
        invFun := fun i => ⟨(⟨i.2.val, i.2.isLt.trans i.1.isLt⟩, i.1), i.2.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr equiv, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => j), Finset.sum_range_id, Nat.choose_two_right]
  have inj : Function.Injective encode := by
    intro x y eq
    apply independent_bits hB
    rw [← correct, ← correct, eq]
  have h := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, edgeCard,
    ← pow_mul, mul_comm (n.choose 2) B] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end BarcodeDistanceChallenge
