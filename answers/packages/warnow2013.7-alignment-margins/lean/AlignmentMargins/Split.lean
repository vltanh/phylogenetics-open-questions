module

public import AlignmentMargins.Defs
import AlignmentMargins.Moments

@[expose] public section

namespace AlignmentMarginsProof

open AlignmentMargins Finset
open scoped Classical

/-- `thm:predict` Strict four-point comparison with both cross pairings. -/
theorem quartet_certificate {X : Type*} (truth low high : X → X → ℝ)
    (hbound : ∀ i j, low i j ≤ truth i j ∧ truth i j ≤ high i j)
    (a b c d : X) (hcert : quartetCert low high a b c d) :
    quartetCert truth truth a b c d := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hcert
  apply lt_min
  · exact (add_le_add (hbound a b).2 (hbound c d).2).trans_lt
      (h₁.trans_le (add_le_add (hbound a c).1 (hbound b d).1))
  · exact (add_le_add (hbound a b).2 (hbound c d).2).trans_lt
      (h₂.trans_le (add_le_add (hbound a d).1 (hbound b c).1))

private theorem split_corr_pos {n : ℕ} (M : Model n) (i j : Fin n) : 0 < corr M i j := by
  unfold corr
  refine prod_pos fun v _ => ?_
  split
  · exact M.positive v
  · exact one_pos

private theorem split_factor_le {n : ℕ} (S : Finset (Fin n)) (a b c d : Fin n)
    (h : ¬ ((a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨
      (c ∈ S ∧ d ∈ S ∧ a ∉ S ∧ b ∉ S)))
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    (if (a ∈ S) ≠ (b ∈ S) then x else 1) *
      (if (c ∈ S) ≠ (d ∈ S) then x else 1) ≤
    (if (a ∈ S) ≠ (c ∈ S) then x else 1) *
      (if (b ∈ S) ≠ (d ∈ S) then x else 1) := by
  have hsq : x * x ≤ 1 := by
    simpa using mul_le_mul hx'.le hx'.le hx.le zero_le_one
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
    simp [ha, hb, hc, hd, hsq] at h ⊢

private theorem split_within_lt {n : ℕ} (M : Model n) (a b c d : Fin n)
    (h : modelDistance M a b + modelDistance M c d <
      modelDistance M a c + modelDistance M b d) :
    ∃ v : Fin M.k, (a ∈ splitSide M v ∧ b ∈ splitSide M v ∧
      c ∉ splitSide M v ∧ d ∉ splitSide M v) ∨
      (c ∈ splitSide M v ∧ d ∈ splitSide M v ∧
      a ∉ splitSide M v ∧ b ∉ splitSide M v) := by
  by_contra! hn
  have hprod : corr M a b * corr M c d ≤ corr M a c * corr M b d := by
    unfold corr
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro v _
      have hp := M.positive v
      split_ifs <;> positivity
    · intro v _
      apply split_factor_le _ _ _ _ _ _ _ (M.positive v) (M.belowOne v)
      simpa using hn v
  have hlog := Real.log_le_log
    (mul_pos (split_corr_pos M a b) (split_corr_pos M c d)) hprod
  rw [Real.log_mul (split_corr_pos M a b).ne' (split_corr_pos M c d).ne',
    Real.log_mul (split_corr_pos M a c).ne' (split_corr_pos M b d).ne'] at hlog
  unfold modelDistance at h
  linarith

/-- `thm:predict` A strict comparison with one rival forces a separating edge. -/
theorem split_quartet_witness {n : ℕ} (M : Model n) (a b c d : Fin n)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (h : high a b + high c d < max (low a c + low b d) (low a d + low b c)) :
    ∃ v : Fin M.k, (a ∈ splitSide M v ∧ b ∈ splitSide M v ∧
      c ∉ splitSide M v ∧ d ∉ splitSide M v) ∨
      (c ∈ splitSide M v ∧ d ∈ splitSide M v ∧
      a ∉ splitSide M v ∧ b ∉ splitSide M v) := by
  have hlt := (add_le_add (hbound a b).2 (hbound c d).2).trans_lt h
  rcases lt_max_iff.mp hlt with h₁ | h₂
  · exact split_within_lt M a b c d (h₁.trans_le
      (add_le_add (hbound a c).1 (hbound b d).1))
  · have hsymm : modelDistance M c d = modelDistance M d c := by
      unfold modelDistance corr
      simp only [ne_comm]
    rw [hsymm] at h₂
    obtain ⟨w, hw⟩ := split_within_lt M a b d c (h₂.trans_le
      (add_le_add (hbound a d).1 (hbound b c).1))
    exact ⟨w, by tauto⟩

private theorem split_lift {n : ℕ} (M : Model n) {u v w z : Fin M.k}
    (hpar : M.parent u = some v)
    (hu : Relation.ReflTransGen (fun x y => M.parent y = some x) u z)
    (hw : Relation.ReflTransGen (fun x y => M.parent y = some x) w z) :
    Relation.ReflTransGen (fun x y => M.parent y = some x) u w ∨
    Relation.ReflTransGen (fun x y => M.parent y = some x) w v := by
  induction hu with
  | refl =>
    rcases hw.cases_tail with h | ⟨p, hwp, hp⟩
    · left
      rw [h]
    · right
      rwa [← Option.some.inj (hp.symm.trans hpar)]
  | @tail p q hup hpq ih =>
    rcases hw.cases_tail with h | ⟨p', hwp, hp'⟩
    · exact .inl (h ▸ hup.tail hpq)
    · apply ih
      rwa [← Option.some.inj (hp'.symm.trans hpq)]

private theorem split_below {n : ℕ} (M : Model n) (v : Fin M.k) (a : Fin n) :
    a ∈ splitSide M v ↔ Relation.ReflTransGen
      (fun x y => M.parent y = some x) v (M.tip a) := by
  simp [splitSide, below]

private theorem split_bridge {n : ℕ} (M : Model n) {u v w : Fin M.k}
    (hpar : M.parent u = some v) {a b : Fin n}
    (ha : a ∈ splitSide M u) (hb : b ∉ splitSide M u)
    (ha' : a ∈ splitSide M w) (hb' : b ∈ splitSide M w) :
    splitSide M v ⊆ splitSide M w := by
  simp only [split_below] at ha hb ha' hb'
  rcases split_lift M hpar ha ha' with h | h
  · exact False.elim (hb (h.trans hb'))
  · intro c hc
    exact (split_below M w c).mpr (h.trans ((split_below M v c).mp hc))

private theorem split_path_cross {X : Type*} (E : X → X → Prop) (S : Set X) {x y : X}
    (h : Relation.ReflTransGen E x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b, E a b ∧ a ∈ S ∧ b ∉ S := by
  induction h with
  | refl => contradiction
  | @tail a b _ hab ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, b, hab, ha, hy⟩
    · exact ih ha

private def split_mixed {n : ℕ} (M : Model n) (S : Finset (Fin n)) (v : Fin M.k) : Prop :=
  ∃ i j, i ∈ S ∧ j ∉ S ∧ i ∈ splitSide M v ∧ j ∈ splitSide M v

private theorem split_crossing {n : ℕ} (M : Model n) (S : Finset (Fin n))
    (hmiss : ∀ u, u ≠ M.root → S ≠ splitSide M u)
    (v : Fin M.k) (hv : split_mixed M S v)
    (hmax : ∀ u, split_mixed M S u → u ≤ v) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ U ⊂ S ∧
      ∀ a b, a ∈ U → b ∈ S \ U → a ∈ splitSide M v ∧
      ∀ w, a ∈ splitSide M w → b ∈ splitSide M w → splitSide M v ⊆ splitSide M w := by
  obtain ⟨i, j, hi, hj, hiv, hjv⟩ := hv
  obtain ⟨u, hpar, hiu⟩ : ∃ u, M.parent u = some v ∧ i ∈ splitSide M u := by
    simp only [split_below] at hiv hjv ⊢
    rcases hiv.cases_head with h | h
    · rcases hjv.cases_head with h' | ⟨c, hc, _⟩
      · exact False.elim (hj (M.tip.injective (h.symm.trans h') ▸ hi))
      · exact False.elim ((M.leaves v).mp ⟨i, h.symm⟩ ⟨c, hc⟩)
    · exact h
  have hlt := M.ordered u v hpar
  have hsub : splitSide M u ⊆ S := by
    intro k hk
    by_contra h
    exact hlt.not_ge (hmax u ⟨i, k, hi, h, hiu, hk⟩)
  have hu : u ≠ M.root := fun h => by
    have he := (M.uniqueRoot u).mpr h
    simp [hpar] at he
  refine ⟨splitSide M u, ⟨i, hiu⟩,
    ⟨hsub, fun h => hmiss u hu (Subset.antisymm h hsub)⟩, ?_⟩
  intro a b ha hb
  refine ⟨?_, fun _ => split_bridge M hpar ha (mem_sdiff.mp hb).2⟩
  exact (split_below M v a).mpr (.head hpar ((split_below M u a).mp ha))

private theorem split_mixed_compl {n : ℕ} (M : Model n) (S : Finset (Fin n)) (v : Fin M.k) :
    split_mixed M Sᶜ v ↔ split_mixed M S v := by
  simp only [split_mixed, mem_compl, not_not]
  constructor <;> rintro ⟨i, j, hi, hj, hi', hj'⟩ <;> exact ⟨j, i, hj, hi, hj', hi'⟩

/-- `thm:predict` Crossing witnesses can depend on cuts of the two proposed sides. -/
theorem split_cut_certificate {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (hcuts : ∀ U V : Finset (Fin n), U.Nonempty → U ⊂ A → V.Nonempty → V ⊂ Aᶜ →
      ∃ a b c d, a ∈ U ∧ b ∈ A \ U ∧ c ∈ V ∧ d ∈ Aᶜ \ V ∧
        high a b + high c d < max (low a c + low b d) (low a d + low b c)) :
    internalSplit M A := by
  refine ⟨ha, hb, ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]
    omega)
  have hroot : split_mixed M A M.root :=
    ⟨i, j, hi, mem_compl.mp hj, model_root_all M i, model_root_all M j⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image (univ.filter (split_mixed M A)) id
    ⟨M.root, mem_filter.mpr ⟨mem_univ _, hroot⟩⟩
  simp only [mem_filter, mem_univ, true_and, id_eq] at hv hmax
  obtain ⟨U, hU, hU', hP⟩ := split_crossing M A
    (fun u hu he => hn ⟨u, hu, .inl he⟩) v hv hmax
  have hmiss : ∀ u, u ≠ M.root → Aᶜ ≠ splitSide M u := by
    intro u hu he
    apply hn
    refine ⟨u, hu, .inr ?_⟩
    rw [← he, ← compl_eq_univ_sdiff, compl_compl]
  obtain ⟨V, hV, hV', hQ⟩ := split_crossing M Aᶜ hmiss v
    ((split_mixed_compl M A v).mpr hv) (fun u hu => hmax u ((split_mixed_compl M A u).mp hu))
  obtain ⟨a, b, c, d, hau, hbu, hcv, hdv, h⟩ := hcuts U V hU hU' hV hV'
  obtain ⟨hav, hPw⟩ := hP a b hau hbu
  obtain ⟨hcv, hQw⟩ := hQ c d hcv hdv
  obtain ⟨w, hw⟩ := split_quartet_witness M a b c d low high hbound h
  rcases hw with ⟨haw, hbw, hcw, _⟩ | ⟨hcw, hdw, haw, _⟩
  · exact hcw (hPw w haw hbw hcv)
  · exact haw (hQw w hcw hdw hav)

private theorem split_spanning_cross {n : ℕ} (A : Finset (Fin n)) (P : Fin n → Fin n → Prop)
    (hp : spans (↑A : Set (Fin n)) P) (U : Finset (Fin n)) (hU : U.Nonempty)
    (hU' : U ⊂ A) : ∃ a b, a ∈ U ∧ b ∈ A \ U ∧ P a b := by
  obtain ⟨i, hi⟩ := hU
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hU'.2
  obtain ⟨a, b, hab, ha, hb⟩ := split_path_cross P ↑U (hp.2 i j (hU'.1 hi) hj) hi hj'
  exact ⟨a, b, ha, mem_sdiff.mpr ⟨(hp.1 a b hab).2.1, hb⟩, hab⟩

/-- `thm:predict` All Cartesian combinations of spanning pair sets certify the split. -/
theorem split_certificate {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (P Q : Fin n → Fin n → Prop)
    (hp : spans (↑A : Set (Fin n)) P) (hq : spans ((↑A : Set (Fin n))ᶜ) Q)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (hcert : ∀ a b c d, P a b → Q c d → quartetCert low high a b c d) :
    internalSplit M A := by
  apply split_cut_certificate M A ha hb low high hbound
  intro U V hU hU' hV hV'
  have hq' : spans (↑Aᶜ : Set (Fin n)) Q := by simpa using hq
  obtain ⟨a, b, hau, hbu, hab⟩ := split_spanning_cross A P hp U hU hU'
  obtain ⟨c, d, hcv, hdv, hcd⟩ := split_spanning_cross Aᶜ Q hq' V hV hV'
  exact ⟨a, b, c, d, hau, hbu, hcv, hdv,
    (lt_min_iff.mp (hcert a b c d hab hcd)).1.trans_le (le_max_left _ _)⟩

end AlignmentMarginsProof
