module
public import Strata.Results
public section

namespace StrataChallenge
open Strata

theorem cut_necessity {n k r : ℕ} (hn : 4 ≤ n) (M : Matrix n k) (h : Good M r) :
    Triples M r :=
  Strata.cut_necessity hn M h

theorem cut_sufficiency {n k r : ℕ} (M : Matrix n k) (hi : IntersectFour M) (ht : Triples M r) :
    Good M r :=
  Strata.cut_sufficiency M hi ht

theorem finite_filter {n d k r : ℕ} (hn : 4 ≤ n) (hk : 0 < k) (hr : 0 < r)
    (g : Fin n → Fin d) (p : Fin d → ℝ) (hp : Interior p) :
    1 - success k r g p ≤ finiteBound k r g p :=
  Strata.finite_filter hn hk hr g p hp

theorem sharp_threshold {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (p a : Fin d → ℝ)
    (g : (n : ℕ) → Fin n → Fin d) (k : ℕ → ℕ) (c : ℝ)
    (hp : Interior p) (ha : Growth g a) (hc : 0 < c)
    (hk : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds c)) :
    (c < threshold p a → Filter.Tendsto (fun n => success (k n) r (g n) p) Filter.atTop (nhds 0)) ∧
    (threshold p a < c → Filter.Tendsto (fun n => success (k n) r (g n) p) Filter.atTop (nhds 1)) :=
  Strata.sharp_threshold hd hr p a g k c hp ha hc hk

theorem homogeneous (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    threshold (fun _ : Fin 1 => p) (fun _ => 1) = 3 / (-Real.log (1-p^3)) :=
  Strata.homogeneous p h0 h1

theorem rare_strata (g : (n : ℕ) → Fin n → Fin 2)
    (hg : Growth g (fun a => if a = 0 then (1 : ℝ)/1000 else 1))
    (k : ℕ → ℕ)
    (hk : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 60)) :
    Filter.Tendsto (fun n => success (k n) 1 (g n)
      (fun a => if a = 0 then (1 : ℝ)/10 else 9/10)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => ((size (g n) 0).choose 2 : ℝ) * size (g n) 1 *
      ((991 : ℝ)/1000)^(k n)) Filter.atTop Filter.atTop :=
  Strata.rare_strata g hg k hk

end StrataChallenge
