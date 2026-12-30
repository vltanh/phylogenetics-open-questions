import ConsistentScan.Hardness

namespace ConsistentScan

open scoped Classical

open scoped BigOperators

noncomputable section

abbrev SequenceSite {R : Type*} (n : R → ℕ) := Σ r : R, Fin (n r)

def sequenceMass {R A : Type*} [Fintype R] [Fintype A]
    (n : R → ℕ) (p : R → A → ℚ) (x : SequenceSite n → A) : ℚ :=
  ∏ u, p u.1 (x u)

/-- Different candidate shapes embed into the same actual input sequences. -/
def placeInto {R : Type*} (L : Layout R) (n : R → ℕ)
    (hlen : ∀ r, occupied (L.length r) + L.slack r = n r)
    (g : Placement L) : Site L ↪ SequenceSite n where
  toFun v := ⟨v.1, ⟨(rowEmbedding (L.length v.1) (g v.1) v.2).val,
    by rw [← hlen v.1]; exact (rowEmbedding (L.length v.1) (g v.1) v.2).is_lt⟩⟩
  inj' := by
    rintro ⟨r, s⟩ ⟨r', t⟩ h
    have hr : r = r' := congrArg Sigma.fst h
    subst r'
    have hv : (rowEmbedding (L.length r) (g r) s).val =
        (rowEmbedding (L.length r) (g r) t).val := by
      have ht : (⟨(rowEmbedding (L.length r) (g r) s).val,
          by rw [← hlen r]; exact (rowEmbedding (L.length r) (g r) s).is_lt⟩ : Fin (n r)) =
        ⟨(rowEmbedding (L.length r) (g r) t).val,
          by rw [← hlen r]; exact (rowEmbedding (L.length r) (g r) t).is_lt⟩ := by simpa using h
      exact congrArg (fun v : Fin (n r) => v.val) ht
    have hs := (rowEmbedding (L.length r) (g r)).injective (Fin.ext hv)
    subst t
    rfl

theorem fixed_input_tail {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (n : R → ℕ)
    (hlen : ∀ r, occupied (L.length r) + L.slack r = n r)
    (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (g : Placement L) (t : ℤ) :
    tail (sequenceMass n p) (fun x => score (fun v => x (placeInto L n hlen g v))) t =
      tail (shapeMass L p) score t := by
  classical
  have hm := marginal_injective (placeInto L n hlen g) (fun u a => p u.1 a)
    (fun u => hp u.1) (fun y => if t ≤ score y then (1 : ℚ) else 0)
  have hrow (v : Site L) : (placeInto L n hlen g v).1 = v.1 := rfl
  simp only [tail, eventMass, sequenceMass, shapeMass, mul_ite, mul_one, mul_zero, hrow] at hm ⊢
  convert hm using 1 <;> congr 2 <;> try exact Subsingleton.elim _ _
  all_goals
    funext x
    split_ifs <;> rfl

/-- A single calibrated objective for an adaptively searched catalogue of
literal fragment shapes. Both placement and observed score may depend on data.
The catalogue and positive prior weights must be fixed before observing data. -/
theorem calibrated_source_catalogue {R A S : Type*}
    [Fintype R] [Fintype A] [Fintype S]
    (n : R → ℕ) (L : S → Layout R)
    (hlen : ∀ s r, occupied ((L s).length r) + (L s).slack r = n r)
    (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1) (hn : ∀ r a, 0 ≤ p r a)
    (score : (s : S) → (Site (L s) → A) → ℤ)
    (prior : S → ℚ) (hprior : ∀ s, 0 < prior s) (htotal : ∑ s, prior s ≤ 1)
    (a : ℚ) (ha : 0 ≤ a) (ha1 : a < 1) :
    eventMass (sequenceMass n p) (fun x => ∃ (s : S) (g : Placement (L s)),
      min 1 (((∏ r, (((L s).slack r + (L s).blocks r).choose ((L s).blocks r) : ℚ)) *
        tail (shapeMass (L s) p) (score s)
          (score s (fun v => x (placeInto (L s) n (hlen s) g v)))) / prior s) ≤ a) ≤ a := by
  classical
  have hw : ∀ x, 0 ≤ sequenceMass n p x :=
    fun x => Finset.prod_nonneg (fun u _ => hn u.1 (x u))
  have h := scan_catalogue_bound (E := fun s => Placement (L s))
    (sequenceMass n p) hw
    (fun s g x => score s (fun v => x (placeInto (L s) n (hlen s) g v)))
    prior hprior htotal a ha
  have hcard (s : S) : (Fintype.card (Placement (L s)) : ℚ) =
      ∏ r, (((L s).slack r + (L s).blocks r).choose ((L s).blocks r) : ℚ) := by
    rw [placement_card, Nat.cast_prod]
  have he (s : S) (g : Placement (L s)) (t : ℤ) :
      tail (sequenceMass n p)
        (fun x => score s (fun v => x (placeInto (L s) n (hlen s) g v))) t =
        tail (shapeMass (L s) p) (score s) t :=
    fixed_input_tail (L s) n (hlen s) p hp (score s) g t
  simpa only [clipped_rejection _ _ ha1, he, hcard] using h

set_option maxHeartbeats 2000000 in
/-- Normalization is separate from calibration: it also supplies the endpoint
alpha=1 after clipping. -/
theorem sequence_mass_one {R A : Type*} [Fintype R] [Fintype A]
    (n : R → ℕ) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1) :
    (∑ x : SequenceSite n → A, sequenceMass n p x) = 1 := by
  unfold sequenceMass
  have h := product_mass_one (fun (u : SequenceSite n) a => p u.1 a) (fun u => hp u.1)
  convert h using 1
  congr 2
  exact Subsingleton.elim _ _

end

end ConsistentScan
