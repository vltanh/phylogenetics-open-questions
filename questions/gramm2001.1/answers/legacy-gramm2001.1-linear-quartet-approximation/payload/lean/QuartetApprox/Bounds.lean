module
public import QuartetApprox.Defs
public section
namespace QuartetApprox

/-- Double-count an arbitrary finite covering incidence relation. -/
theorem cover_bound {A B} [DecidableEq A] [DecidableEq B]
    (left : Finset A) (right : Finset B) (members : B → Finset A) (d : ℕ)
    (cover : left ⊆ right.biUnion members) (deg : ∀ j∈right,(members j).card≤d) :
    left.card ≤ right.card*d := by
  calc
    left.card ≤ (right.biUnion members).card := Finset.card_le_card cover
    _ ≤ ∑ j∈right,(members j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j∈right,d := Finset.sum_le_sum deg
    _ = _ := by simp

theorem low_anchor {A} [DecidableEq A] (anchors : Finset A) (ne : anchors.Nonempty)
    (err : A → ℕ) (k : ℕ) (incidence : ∑ a∈anchors,err a = 4*k) :
    ∃ a∈anchors, anchors.card*err a≤4*k := by
  obtain ⟨a,ha,hle⟩ := Finset.exists_min_image anchors err ne
  refine ⟨a,ha,?_⟩
  calc
    _ = ∑ _∈anchors,err a := by simp
    _ ≤ ∑ x∈anchors,err x := Finset.sum_le_sum hle
    _ = _ := incidence

theorem transfer (n k e B f : ℚ) (hn : 4≤n) (hf : 1≤f)
    (anchor : n*e ≤ 4*k) (lifted : B≤k+(n-3)*(1+f)*e) :
    n*B ≤ (n+4*(n-3)*(1+f))*k := by
  nlinarith [mul_le_mul_of_nonneg_left anchor (show 0≤(n-3)*(1+f) by exact mul_nonneg (by linarith) (by linarith)),
    mul_le_mul_of_nonneg_left lifted (show 0≤n by linarith)]

/-- The sample has one coordinate per block; pinning two distinct coordinates
reduces the number of feasible samples by a factor of q². -/
theorem pair_samples (b q : ℕ) (i j : Fin b) (diff : i≠j) (x y : Fin q) :
    (Finset.univ.filter (fun f : Fin b → Fin q => f i=x ∧ f j=y)).card =
      q^(b-2) := by
  classical
  let s (t : Fin b) : Finset (Fin q) := if t=i then {x} else if t=j then {y} else Finset.univ
  have hs : Finset.univ.filter (fun f : Fin b → Fin q => f i=x ∧ f j=y) = Fintype.piFinset s := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx,hy⟩ t
      by_cases h : t=i
      · simpa [s,h] using hx
      by_cases h' : t=j
      · simpa [s,h,h',Ne.symm diff] using hy
      simp [s,h,h']
    · intro h
      exact ⟨by simpa [s] using h i,by simpa [s,Ne.symm diff] using h j⟩
  rw [hs,Fintype.card_piFinset]
  let u : Finset (Fin b) := Finset.univ
  have hi : i∈u := Finset.mem_univ _
  have hj : j∈u.erase i := by simp [u,Ne.symm diff]
  rw [← Finset.prod_erase_mul u _ hi, ← Finset.prod_erase_mul (u.erase i) _ hj]
  have hp : ∏ t∈(u.erase i).erase j,(s t).card = ∏ _t∈(u.erase i).erase j,q := by
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_erase] at ht
    simp [s,ht.1,ht.2.1]
  rw [hp]
  simp [s,u,Ne.symm diff,Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj,Nat.sub_sub]

/-- Averaging over a product sample, with at most three offending pairs per
erroneous triple. k indexes the error triples and m the number of labels. -/
theorem repair_sample {A} [DecidableEq A] (samples : Finset A) (ne : samples.Nonempty)
    (bad : A → ℕ) (k m b q : ℕ)
    (half : m≤2*b*q)
    (witnessed : q^2 * (∑ a∈samples,bad a) ≤ samples.card*3*k) :
    ∃ a∈samples, m^2*bad a≤12*b^2*k := by
  obtain ⟨a,ha,hle⟩ := Finset.exists_min_image samples bad ne
  have hsmall : samples.card * bad a ≤ ∑ u∈samples,bad u := by
    simpa using Finset.sum_le_sum hle
  have hn : 0 < samples.card := Finset.card_pos.mpr ne
  have haux : samples.card*(q^2*bad a) ≤ samples.card*(3*k) := by
    calc
      _ = q^2*(samples.card*bad a) := by ring
      _ ≤ q^2*(∑ a∈samples,bad a) := Nat.mul_le_mul_left _ hsmall
      _ ≤ _ := by simpa [Nat.mul_assoc] using witnessed
  have hbase : q^2*bad a≤3*k := Nat.le_of_mul_le_mul_left haux hn
  refine ⟨a,ha,?_⟩
  calc
    _ ≤ (2*b*q)^2 * bad a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left half _)
    _ = 4*b^2*(q^2*bad a) := by ring
    _ ≤ 4*b^2*(3*k) := Nat.mul_le_mul_left _ hbase
    _ = _ := by ring

theorem local_sum {A} (edges : Finset A) (alg opt : A → ℕ) (fixed f : ℕ) (hf : 1≤f)
    (per : ∀ e∈edges, alg e ≤ f*opt e) :
    fixed + ∑ e∈edges,alg e ≤ f*(fixed+∑ e∈edges,opt e) := by
  have h := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at h
  have base : fixed≤f*fixed := by simpa using Nat.mul_le_mul_right fixed hf
  simpa [Nat.mul_add] using Nat.add_le_add base h

theorem literal_factor (n : ℚ) (hn : 7≤n) :
    n+4*(n-3)*(1+(n-1)/6)≤n^2 := by
  nlinarith [mul_nonneg (show 0≤n by linarith) (show 0≤n-7 by linarith)]

end QuartetApprox
