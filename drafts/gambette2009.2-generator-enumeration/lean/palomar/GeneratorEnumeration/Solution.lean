module
public import GeneratorEnumeration.Results
public noncomputable section

namespace GeneratorEnumerationChallenge
open GeneratorEnumeration Filter

theorem vertex_bound {n} {N : Net n} (hv : valid N) :
    N.core.size≤2*n+3*rank N.core := by
  exact GeneratorEnumeration.vertex_bound hv

theorem leaf_only_infinite {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    ∃ f : ℕ → Net n, (∀ j, valid (f j) ∧ bounded (f j).core k) ∧
    ∀ i j, iso (f i) (f j) → i=j := by
  exact GeneratorEnumeration.leaf_only_infinite hn hk

theorem original_enumeration {k : ℕ} {C : List Core} (hc : catalogue C k) (n r : ℕ) :
    ∃ c : ℕ, (c : ℚ)=originalCount C n r ∧
    hasCount (fun N : Net n => valid N ∧ bounded N.core k ∧ rank N.core=r) c := by
  exact GeneratorEnumeration.original_enumeration hc n r

theorem reduced_enumeration {k : ℕ} {C : List Core} (hc : catalogue C k) (n r : ℕ) :
    ∃ c : ℕ, (c : ℚ)=reducedCount C n r ∧
    hasCount (fun N : Net n => valid N ∧ reduced N ∧ bounded N.core k ∧ rank N.core=r) c := by
  exact GeneratorEnumeration.reduced_enumeration hc n r

theorem reduced_rank_bound {n k} {N : Net n} (hv : valid N) (hr : reduced N) (hk : bounded N.core k) :
    rank N.core≤k*(n-1) := by
  exact GeneratorEnumeration.reduced_rank_bound hv hr hk

theorem rank_three_heads {C : List Core} (hc : catalogue C 3) (d : ℕ) :
    (∑ j ∈ Finset.range (min d 10+1),
      8*(-1 : ℚ)^j*(Nat.choose 10 j : ℚ)*headCoeff C 3 (d-j)) =
        ((rankThreeNumerator[d]?.getD 0 : ℤ) : ℚ) := by
  exact GeneratorEnumeration.rank_three_heads hc d

theorem small_totals {C : List Core} (hc : catalogue C 3) :
    (List.range 6).map (fun j => ∑ r ∈ Finset.range (3*j+1), reducedCount C (j+1) r) =
      [1,210,135888,146509248,221136275265,429134798234790] := by
  exact GeneratorEnumeration.small_totals hc

theorem lagrange_inversion {k : ℕ} {C : List Core} (hc : catalogue C k) {n : ℕ} (hn : 0<n) (r : ℕ) :
    reducedCount C n r=lagrangeCount C n r := by
  exact GeneratorEnumeration.lagrange_inversion hc hn r

theorem level_three_asymptotic {C : List Core} (hc : catalogue C 3) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ deriv rankThreeB t=1 ∧
      let rho := t-rankThreeB t
      let a := Real.sqrt (rho/(2*Real.pi*deriv (deriv rankThreeB) t))
      0<rho ∧ 0<a ∧ Filter.Tendsto (fun n : ℕ =>
        (reducedTotal C 3 n : ℝ)/(a*(n : ℝ)^(-(3/2 : ℝ))*
          (n.factorial : ℝ)/rho^n)) Filter.atTop (nhds 1) := by
  exact GeneratorEnumeration.level_three_asymptotic hc

end GeneratorEnumerationChallenge
