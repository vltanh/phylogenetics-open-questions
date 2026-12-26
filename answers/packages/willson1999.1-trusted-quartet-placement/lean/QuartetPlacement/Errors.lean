module
public import QuartetPlacement.Certificates
public section
namespace QuartetPlacement

theorem endpoint_site (T : Tree) (e q : Addr) (he : valid T e)
    (hq : endpoint T e q) : q ∈ sites T := by
  apply (mem_sites ..).2
  rcases hq with ⟨sv,rfl⟩ | ⟨b,rfl⟩
  · exact sv
  · exact (site_child T q b).2 he

theorem adjacent_separation (T : Tree) (w : Addr → ℕ) (p : Addr) (b : Bool)
    (hp : site T p) : separation T w p (p++[b]) = w p := by
  classical
  unfold separation
  rw [Finset.sum_eq_single p]
  · simp [(adjacent_detect p p b).2 rfl]
  · intro q _ hq
    simp [not_ne_iff.mp (mt (adjacent_detect q p b).1 hq)]
  · exact fun h => False.elim (h ((mem_sites T p).2 hp))

theorem separation_symm (T : Tree) (w : Addr → ℕ) (e f : Addr) :
    separation T w e f = separation T w f e := by
  simp [separation,eq_comm]

/-- Theorem 4. Positive separation against every competing placement is certified
exactly by lower bounds on the weights of incident internal endpoints. -/
theorem robust_certificate (T : Tree) (w : Addr → ℕ) (e : Addr) (r : ℕ)
    (he : valid T e) :
    (∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q, endpoint T e q → r ≤ w q := by
  constructor
  · intro sep q hq
    rcases hq with ⟨sv,rfl⟩ | ⟨b,rfl⟩
    · rw [← adjacent_separation T w q false sv]
      apply sep _ ((site_child T q false).1 sv)
      intro h
      simpa using congrArg List.length h
    · rw [← adjacent_separation T w q b ((site_child T q b).2 he), separation_symm]
      apply sep _ (prefix_valid q [b] T he)
      intro h
      simpa using congrArg List.length h
  · intro enough f hf diff
    have c := (certificate_iff T (endpoint T e) e he).2 (fun _ h => h)
    have witness : ∃ q, endpoint T e q ∧ reply q e ≠ reply q f := by
      by_contra! none
      exact diff (c f hf none)
    obtain ⟨q,hq,hd⟩ := witness
    apply (enough q hq).trans
    unfold separation
    have h := Finset.single_le_sum (f := fun v => if reply v e = reply v f then 0 else w v)
      (fun _ _ => Nat.zero_le _) (endpoint_site T e q he hq)
    simpa [hd] using h

/-- Theorem 4. Uniform error-correcting separation for a full fixed batch. -/
theorem robust_universal (T : Tree) (w : Addr → ℕ) (r : ℕ) :
    (∀ e, valid T e → ∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q ∈ sites T, r ≤ w q := by
  constructor
  · intro sep q hq
    have sv := (mem_sites T q).1 hq
    have hv := site_valid T q sv
    exact (robust_certificate T w q r hv).1 (sep q hv) q (Or.inl ⟨sv,rfl⟩)
  · intro enough e he
    exact (robust_certificate T w e r he).2 (fun q hq => enough q (endpoint_site T e q he hq))

/-- Theorem 4. The number of distinct triples at a branch point is at least n−2,
with equality when two of the three incident components have one leaf. -/
theorem triple_capacity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b+c ≤ a*b*c+2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  simp only [Nat.succ_eq_add_one]
  nlinarith [Nat.zero_le (a*b*c),Nat.zero_le (a*b),Nat.zero_le (b*c),Nat.zero_le (a*c)]

end QuartetPlacement
