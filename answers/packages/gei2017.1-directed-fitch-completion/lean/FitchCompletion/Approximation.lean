import FitchCompletion.Certificates

namespace FitchCompletion

/-- An integer-scaled approximation-transfer inequality. For positive q,t and
p>=1 it states that a/q approximation loses at most the factor 1+1/t when
M>=t*n^2. No optimization hardness axiom is involved. -/
theorem approximation_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t*p+1) := by
  obtain ⟨S, hr, hbound⟩ := completion_extract G H hF hsuper hM
  refine ⟨S, hr, ?_⟩
  have h1 := Nat.le_trans (Nat.mul_le_mul_left q hbound) hcost
  have h2 := Nat.mul_le_mul_left t h1
  have h3 : t*(M*p+n*n) ≤ M*(t*p+1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have he : t*(M*p) = M*(t*p) := by ac_rfl
    rw [he]
    exact Nat.add_le_add_left hscale _
  have h4 := Nat.mul_le_mul_left a h3
  have he1 : t*(q*(M*(n-selectedCount S))) = M*(t*q*(n-selectedCount S)) := by ac_rfl
  have he2 : t*(a*(M*p+n*n)) = a*(t*(M*p+n*n)) := by ac_rfl
  have he3 : a*(M*(t*p+1)) = M*(a*(t*p+1)) := by ac_rfl
  rw [he1, he2] at h2
  rw [he3] at h4
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h4) hM

theorem approximation_ratio {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hp : 0 < p) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  obtain ⟨S, hr, h⟩ := approximation_transfer G H hF hsuper hM p a q t hscale hcost
  refine ⟨S, hr, ?_⟩
  have he : t*p+1 ≤ (t+1)*p := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hm := Nat.mul_le_mul_left a he
  simpa only [Nat.mul_assoc] using Nat.le_trans h hm

end FitchCompletion
