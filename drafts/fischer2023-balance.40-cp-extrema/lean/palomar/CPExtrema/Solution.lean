module
public import CPExtrema.Main
public noncomputable section
namespace CPExtremaChallenge
open CPExtrema Filter Topology
open scoped BigOperators

theorem escapeLimit (x : ℝ) (hx : 3/4≤x) : Tendsto (fun k : ℕ => ((H^[k]) x)^((2:ℝ)⁻¹^k)) atTop (𝓝 (coordinate x)) ∧ coordinate (H x)=(coordinate x)^2 := by
  apply CPExtrema.escapeLimit <;> assumption

theorem roundingGap (x : ℝ) (hx : x=3/4 ∨ 5/4≤x) : x<coordinate x ∧ coordinate x<x+1/2 := by
  apply CPExtrema.roundingGap <;> assumption

theorem minimumFloor (P : ℝ → ℝ) (hP : MinScale P) (n : ℕ) (hn : 1≤n) : (low n : ℤ)=⌊2*L P n-1/2⌋ := by
  apply CPExtrema.minimumFloor <;> assumption

theorem maximumFloor (β : ℝ) (hβ : MaxScale β) (n : ℕ) (hn : 2≤n) : (high n : ℤ)=⌊2*M β n+1/2⌋ := by
  apply CPExtrema.maximumFloor <;> assumption

theorem additiveCorrections (P : ℝ → ℝ) (β : ℝ) (hp : MinScale P) (hb : MaxScale β) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, |(low n : ℝ)-(2*L P n-1/2-c/L P n)| ≤ C/(L P n)^3 ∧ |(high n : ℝ)-(2*M β n+1/2-c/M β n)| ≤ C/(M β n)^3 := by
  apply CPExtrema.additiveCorrections <;> assumption

theorem minimumSum (n : ℕ) (hn : 1≤n) : (low n : ℚ)=1+finiteSum n := by
  apply CPExtrema.minimumSum <;> assumption

theorem maximumSum (n : ℕ) (hn : 2≤n) : (high n : ℚ)=2+finiteSum (2^(n-2)) := by
  apply CPExtrema.maximumSum <;> assumption

theorem modularState (m n : ℕ) (hm : 3≤m) (ho : Odd m) (hn : 1≤n) : (residues n m).1<m ∧ (residues n m).2<m ∧ ((residues n m).1+1)%m=low n%m ∧ ((residues n m).2+1)%m=low (n+1)%m := by
  apply CPExtrema.modularState <;> assumption
end CPExtremaChallenge
