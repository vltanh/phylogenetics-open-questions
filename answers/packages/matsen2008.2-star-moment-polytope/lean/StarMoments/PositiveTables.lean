module

public import StarMoments.OutsideTables

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

theorem average_closed (f : Locations k m ↪ Fin n) (hk : 0 < k) (hm : 0 < m)
    (a b : Choices k m) (h : a ≠ b) :
    closedCFN (fun z => (outsideTable f a z + outsideTable f b z) / 2) := by
  rw [closed_iff_star]
  have he : fourier (fun z => (outsideTable f a z + outsideTable f b z) / 2) =
      meanProfile (outsidePoint f a) (outsidePoint f b) := by
    funext A
    rw [fourier_div,fourier_add,outside_fourier,outside_fourier]
    rfl
  rw [he]
  exact average_star f hk hm a b h

/-- `thm:positive` Even on positive laws a large list of halfspaces is necessary. -/
theorem positive_count {T : Type} [Fintype T] (hm : 0 < m) (hn : 2*(k+1) + m ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((k+1)*m) ≤ Fintype.card T + 2 ^ (k + m) := by
  obtain ⟨f⟩ : Nonempty (Locations (k+1) m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Locations,mul_comm (k+1)] using hn)
  let U := (Fin k → Bool) × (Fin m → Bool)
  let R (a : Choices (k+1) m) : T ⊕ U → Prop :=
    Sum.elim (fun j => (∀ z, 0 < outsideTable f a z) ∧
      pair (c j) (outsideTable f a) < b j) (fun uv => a = signedPattern uv.1 uv.2)
  have hex (a : Choices (k+1) m) : ∃ t, R a t := by
    by_cases hp : ∀ z, 0 < outsideTable f a z
    · have hn : ¬ closedCFN (outsideTable f a) := by
        rw [closed_iff_star,outside_fourier]
        exact outside_not_star f a (by omega) hm
      rw [hdesc _ hp (outside_total f a (by omega) hm)] at hn
      obtain ⟨j,hj⟩ := not_forall.mp hn
      exact ⟨.inl j,hp,lt_of_not_ge hj⟩
    · obtain ⟨u,v,he⟩ := bad_pattern hm hp
      exact ⟨.inr (u,v),he⟩
  choose code hcode using hex
  have hi : Function.Injective code := by
    intro a d he
    have ha := hcode a
    have hd := hcode d
    rw [← he] at hd
    cases h : code a with
    | inr uv =>
      rw [h] at ha hd
      exact Eq.trans ha (Eq.symm hd)
    | inl j =>
      rw [h] at ha hd
      simp only [R,Sum.elim_inl] at ha hd
      by_contra hne
      have hs := average_closed f (by omega) hm a d hne
      have hh := ((hdesc _ (fun z => div_pos (add_pos (ha.1 z) (hd.1 z)) (by norm_num))
        (closed_law hs).2).mp hs) j
      rw [pair_mean] at hh
      linarith [ha.2,hd.2]
  have hcard := Fintype.card_le_of_injective _ hi
  simpa [U,Choices,Fintype.card_fun,← pow_mul,pow_add,mul_comm m,Nat.add_mul] using hcard

end StarMoments
