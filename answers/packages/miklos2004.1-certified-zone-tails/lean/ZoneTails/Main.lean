import ZoneTails.Defs

namespace ZoneTails

open scoped BigOperators

theorem square_module (c a b : ℕ) (K : Table) (t : Kind) :
    modulePaths (squareArcs c K t) a b =
      if a ≤ c ∧ b ≤ c then [K t a b] else [] := by
  sorry

theorem upper_module (c a b : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    modulePaths (squareArcs c K t ++ tailArcs c e t) a b = [upper c K e t a b] := by
  sorry

theorem arc_count (c : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    (squareArcs c K t ++ tailArcs c e t).length ≤ 20 * (c + 1) ^ 2 := by
  sorry

theorem state_count (c : ℕ) (K : Table) (e : Envelope) (t : Kind) :
    stateCount (squareArcs c K t ++ tailArcs c e t) ≤ 10 * (c + 1) := by
  sorry

theorem compiled_likelihoods {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ) :
    likelihood Ω (compiledTable c K none) Q = likelihood Ω (lower c K) Q ∧
    likelihood Ω (compiledTable c K (some e)) Q = likelihood Ω (upper c K e) Q := by
  sorry

theorem likelihood_bracket {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ o, 0 ≤ Q o) (he : e.Valid c K) :
    likelihood Ω (lower c K) Q ≤ likelihood Ω K Q ∧
      likelihood Ω K Q ≤ likelihood Ω (upper c K e) Q := by
  sorry

theorem lower_is_conditioning {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (Q : Skeleton m n → ℝ) (o : Skeleton m n)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ p, 0 ≤ Q p)
    (hpos : 0 < likelihood Ω (lower c K) Q) :
    posterior Ω (lower c K) Q o = restrictedPosterior Ω K Q c o := by
  sorry

theorem posterior_certificate {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hQ : ∀ o, 0 ≤ Q o) (he : e.Valid c K)
    (hpos : 0 < likelihood Ω (lower c K) Q) :
    totalVariation Ω (posterior Ω K Q) (posterior Ω (lower c K) Q) =
      1 - likelihood Ω (lower c K) Q / likelihood Ω K Q ∧
    totalVariation Ω (posterior Ω K Q) (posterior Ω (lower c K) Q) ≤
      1 - likelihood Ω (lower c K) Q / likelihood Ω (upper c K e) Q := by
  sorry

theorem cap_exact {m n c : ℕ} (Ω : Finset (Skeleton m n))
    (K : Table) (e : Envelope) (Q : Skeleton m n → ℝ)
    (hm : m ≤ c) (hn : n ≤ c) :
    likelihood Ω (lower c K) Q = likelihood Ω K Q ∧
      likelihood Ω K Q = likelihood Ω (upper c K e) Q := by
  sorry

end ZoneTails
