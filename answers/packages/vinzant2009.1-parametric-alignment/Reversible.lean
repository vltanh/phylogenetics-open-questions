import Std

/-! Integer polynomial identities for the finite-time nucleotide models.
At rational generator parameters a common positive denominator clears all
entries. The identities in the powers then pass to the matrix exponential
by its power series. The two groups below are the purines and pyrimidines. -/
namespace ParametricAlignment.Reversible

structure Four where
  a : Int
  g : Int
  c : Int
  t : Int

def total (p : Four) : Int := p.a + p.g + p.c + p.t

def mean (p f : Four) : Int := p.a*f.a + p.g*f.g + p.c*f.c + p.t*f.t

/-- The transversion exchangeability is b; the two transition
exchangeabilities are b+r and b+y. We allow unnormalised frequencies. -/
def step (p : Four) (b r y : Int) (f : Four) : Four :=
  ⟨b*(mean p f - total p*f.a) + r*p.g*(f.g-f.a),
   b*(mean p f - total p*f.g) + r*p.a*(f.a-f.g),
   b*(mean p f - total p*f.c) + y*p.t*(f.t-f.c),
   b*(mean p f - total p*f.t) + y*p.c*(f.c-f.t)⟩

theorem mean_step (p f : Four) (b r y : Int) : mean p (step p b r y f) = 0 := by
  simp only [mean, step, total, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

def power (p : Four) (b r y : Int) (f : Four) : Nat → Four
  | 0 => f
  | n+1 => step p b r y (power p b r y f n)

/-- Every positive power has the same frequency-normalised cross-group
entry, independent of the two transition exchangeabilities. Choosing f to
be either coordinate vector on the right extracts an actual matrix column. -/
theorem cross_group_power (p f : Four) (b r y : Int) (ha : f.a = 0) (hg : f.g = 0)
    (n : Nat) :
    (power p b r y f (n+1)).a = (- (b * total p))^n * (b * mean p f) ∧
    (power p b r y f (n+1)).g = (- (b * total p))^n * (b * mean p f) := by
  induction n with
  | zero => simp [power, step, ha, hg]
  | succ n ih =>
    have hm : mean p (power p b r y f (n+1)) = 0 := mean_step ..
    obtain ⟨hA,hG⟩ := ih
    change (step p b r y (power p b r y f (n+1))).a = _ ∧
      (step p b r y (power p b r y f (n+1))).g = _
    simp [step, hm, hA, hG, Int.pow_succ, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The Cayley–Hamilton entry test needs only the common fourth-order
recurrence. This formulation also applies to frequency-cross-multiplied entries. -/
theorem four_terms {α : Type} (next : α → α → α → α → α) (u v : Nat → α)
    (hu : ∀ n, u (n+4) = next (u n) (u (n+1)) (u (n+2)) (u (n+3)))
    (hv : ∀ n, v (n+4) = next (v n) (v (n+1)) (v (n+2)) (v (n+3)))
    (h : ∀ k, k < 4 → u k = v k) (n : Nat) : u n = v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 4
    · exact h n small
    · obtain ⟨k,rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
      rw [hu, hv, ih k (by omega), ih (k+1) (by omega),
        ih (k+2) (by omega), ih (k+3) (by omega)]

end ParametricAlignment.Reversible
