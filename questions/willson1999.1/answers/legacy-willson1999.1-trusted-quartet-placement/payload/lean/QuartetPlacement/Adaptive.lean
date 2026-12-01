module
public import QuartetPlacement.Errors
public section
namespace QuartetPlacement

theorem centroid_descend (T : Tree) (w : Addr → Bool) (out h : ℕ) (hp : 1 ≤ h)
    (large : h < count T w) (total : out + count T w ≤ 2*h) :
    ∃ q, site T q ∧ balanced h (buckets T w out q) := by
  induction T generalizing w out with
  | leaf =>
    simp only [count] at large
    have small : (w []).toNat ≤ 1 := by cases w [] <;> decide
    omega
  | fork l r il ir =>
    let L := count l (fun s => w (false::s))
    let R := count r (fun s => w (true::s))
    have eq : count (.fork l r) w = (w []).toNat + L + R := rfl
    rw [eq] at large total
    by_cases hl : h < L
    · obtain ⟨q,s,b⟩ := il (fun s => w (false::s)) (out+(w []).toNat+R) hl
        (by change out+(w []).toNat+R+L ≤ 2*h; omega)
      exact ⟨false::q,s,b⟩
    by_cases hr : h < R
    · obtain ⟨q,s,b⟩ := ir (fun s => w (true::s)) (out+(w []).toNat+L) hr
        (by change out+(w []).toNat+L+R ≤ 2*h; omega)
      exact ⟨true::q,s,b⟩
    refine ⟨[], trivial, ?_⟩
    change out+(w []).toNat ≤ h ∧ L ≤ h ∧ R ≤ h
    have hw : (w []).toNat ≤ 1 := by cases w [] <;> decide
    omega

/-- Theorem 1. A trusted quartet query halves any set of at least two candidate
insertion edges, rounded upwards. -/
theorem balanced_query (T : Tree) (w : Addr → Bool) (m : ℕ) (hm : m = count T w)
    (large : 2 ≤ m) : ∃ q, site T q ∧ balanced ((m+1)/2) (buckets T w 0 q) := by
  apply centroid_descend T w 0 _ (by omega) (by omega) (by omega)

end QuartetPlacement
