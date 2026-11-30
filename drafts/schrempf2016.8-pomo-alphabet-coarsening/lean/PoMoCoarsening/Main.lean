import PoMoCoarsening.Defs

namespace PoMoCoarsening

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
variable (q : A → A → ℝ) (f : A → B) (N : ℕ)
variable (drift : (B → ℕ) → (Observation B → ℝ) → ℝ)

def test (d : B) : Observation B → ℝ
  | Sum.inl _ => 0
  | Sum.inr v => (v d : ℝ)

lemma mutation_test (c d z : B) (hz : z ≠ c) :
    test z (mutationObservation N c d) = if d = z then 1 else 0 := by
  by_cases hcd : c = d
  · subst d
    simp [mutationObservation, test, Ne.symm hz]
  · by_cases hdz : d = z
    · subst d
      simp [mutationObservation, hcd, test, counts, hz]
    · simp [mutationObservation, hcd, test, counts, hz, hdz, Ne.symm hdz]

lemma boundary_test (a : A) (d : B) (hd : d ≠ f a) :
    boundaryAction q f N a (test d) = (N : ℝ) * aggregateRate q f a d := by
  simp_rw [boundaryAction, mutation_test N _ _ d hd]
  simp [test]

lemma boundary_eq_of_rates (a b : A) (hab : f a = f b)
    (hr : ∀ d, d ≠ f a → aggregateRate q f a d = aggregateRate q f b d)
    (φ : Observation B → ℝ) :
    boundaryAction q f N a φ = boundaryAction q f N b φ := by
  unfold boundaryAction
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = f a
  · subst d
    simp [hab, mutationObservation]
  · rw [hr d hd, hab]

lemma boundary_zero_of_rates (a : A)
    (hr : ∀ d, d ≠ f a → aggregateRate q f a d = 0)
    (φ : Observation B → ℝ) : boundaryAction q f N a φ = 0 := by
  unfold boundaryAction
  have hs : (∑ d, aggregateRate q f a d *
      (φ (mutationObservation N (f a) d) - φ (Sum.inl (f a)))) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d = f a
    · subst d
      simp [mutationObservation]
    · rw [hr d hd, zero_mul]
  rw [hs, mul_zero]

theorem lumpable_iff (hN : 2 ≤ N) :
    Lumpable q f N drift ↔ MutationLumpable q f ∧ InternalClosed q f := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  constructor
  · intro h
    constructor
    · intro a b hab d hd
      have hobs : observe f (Sum.inl a : State A N) = observe f (Sum.inl b : State A N) := by
        simp [observe, hab]
      have he := h (Sum.inl a) (Sum.inl b) trivial trivial hobs (test d)
      change boundaryAction q f N a (test d) = boundaryAction q f N b (test d) at he
      rw [boundary_test q f N a d hd,
        boundary_test q f N b d (by simpa [← hab] using hd)] at he
      exact mul_left_cancel₀ hNr he
    · intro a b hab hq hf x hx d hd
      let i : Fin (N - 1) := ⟨0, by omega⟩
      have hobs : observe f (Sum.inl x : State A N) = observe f (Sum.inr (a, b, i)) := by
        simp [observe, hf, hx]
      have he := h (Sum.inl x) (Sum.inr (a, b, i)) trivial ⟨hab, hq⟩ hobs (test d)
      have hd' : d ≠ f x := by simpa [hx] using hd
      have hz : boundaryAction q f N x (test d) = 0 := by
        simpa [action, hf] using he
      rw [boundary_test q f N x d hd'] at hz
      exact (mul_eq_zero.mp hz).resolve_left hNr
  · rintro ⟨hm, hi⟩ x y hx hy he φ
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : f a = f b := Sum.inl.inj he
        exact boundary_eq_of_rates q f N a b hab (hm a b hab) φ
      | inr p =>
        rcases p with ⟨b, c, i⟩
        by_cases hbc : f b = f c
        · have hab : f a = f b := by simpa [observe, hbc] using he
          have hz := boundary_zero_of_rates q f N a
            (fun d hd => hi b c hy.1 hy.2 hbc a hab d (by simpa [← hab] using hd)) φ
          simpa [action, hbc] using hz
        · simp [observe, hbc] at he
    | inr p =>
      rcases p with ⟨a, b, i⟩
      cases y with
      | inl c =>
        by_cases hab : f a = f b
        · have hca : f c = f a := by simpa [observe, hab] using he.symm
          have hz := boundary_zero_of_rates q f N c
            (fun d hd => hi a b hx.1 hx.2 hab c hca d (by simpa [← hca] using hd)) φ
          simpa [action, hab] using hz.symm
        · simp [observe, hab] at he
      | inr p' =>
        rcases p' with ⟨c, d, j⟩
        by_cases hab : f a = f b <;> by_cases hcd : f c = f d
        · simp [action, hab, hcd]
        · simp [observe, hab, hcd] at he
        · simp [observe, hab, hcd] at he
        · have hv : counts N (f a) (f b) (i.val + 1) =
              counts N (f c) (f d) (j.val + 1) := by
            simpa [observe, hab, hcd] using he
          simp [action, hab, hcd, hv]

theorem internalClosed_iff_noInternal (ho : OpenBlocks q f) :
    InternalClosed q f ↔ NoInternal q f := by
  constructor
  · intro hi a b hab hq hf
    obtain ⟨x, d, hx, hd, hp⟩ := ho a
    rw [hi a b hab hq hf x hx d hd] at hp
    exact (lt_irrefl 0 hp)
  · intro hn a b hab hq hf
    exact (hn a b hab hq hf).elim

theorem open_blocks_iff (hN : 2 ≤ N) (ho : OpenBlocks q f) :
    Lumpable q f N drift ↔ MutationLumpable q f ∧ NoInternal q f := by
  rw [lumpable_iff q f N drift hN, internalClosed_iff_noInternal q f ho]

theorem internal_edge_obstruction (hN : 2 ≤ N)
    (a b x : A) (d : B) (hab : a ≠ b) (hq : 0 < q a b)
    (hf : f a = f b) (hx : f x = f a) (hd : d ≠ f a)
    (hp : 0 < aggregateRate q f x d) : ¬Lumpable q f N drift := by
  intro h
  have hi := ((lumpable_iff q f N drift hN).mp h).2
  rw [hi a b hab hq hf x hx d hd] at hp
  exact lt_irrefl 0 hp

end PoMoCoarsening
