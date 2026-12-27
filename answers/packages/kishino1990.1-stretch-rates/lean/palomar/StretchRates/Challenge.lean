module
public import StretchRates.Cuts
public section

namespace StretchRatesChallenge
open StretchRates Finset
open scoped Classical
variable {I J A V : Type} {K : ℕ}

theorem report_law [Fintype A] [Fintype V] (g : Bool ⊕ V → ℝ) (a : A → ℝ)
    (G : Law g) (H : Law a) : Law (report g a) := by
  sorry

theorem report_test [Fintype A] [Fintype V] (g : Bool ⊕ V → ℝ) (a : A → ℝ) (v : V → ℝ) :
    ∑ x, report g a x * Sum.elim (fun _ => 0) v x =
    ∑ y, g y * Sum.elim (fun _ => 0) v y := by
  sorry

theorem binary_law (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Bool) :
    Law (binary r t x) := by
  sorry

theorem series (r t u : ℝ) (x z : Bool) :
    ∑ y, binary r t x y * binary r u y z = binary r (t+u) x z := by
  sorry

theorem pair_rate (r t u : ℝ) (x : Bool) :
    ∑ y, binary r t x y * binary r u x (!y) = discord r (t+u) := by
  sorry

theorem invert (r t : ℝ) : -Real.log (1-2*discord r t) = r*t := by
  sorry

theorem switch_law [Fintype I] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (i : I) : Law (switch w b i) := by
  sorry

theorem push [Fintype I] (w p x : I → ℝ) (b : ℝ) (j : I) :
    update w b p x j = ∑ i, p i * x i * switch w b i j := by
  sorry

theorem forward_exact [Fintype I] (w : I → ℝ) (b : ℝ) (p : I → ℝ) (xs : List (I → ℝ)) :
    forward w b p xs = mean p (paths w b xs) := by
  sorry

theorem match_model [Fintype I] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (a : A → ℝ) (xs : List A) :
    score w b (fun _ => a) xs = (xs.map a).prod := by
  sorry

theorem normalized [Fintype I] [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → A → ℝ) (laws : ∀ i, Law (e i)) (n : ℕ) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn xs)) := by
  sorry

theorem maximum [Fintype I] {X : Type} [TopologicalSpace X] (S : Set X)
    (compact : IsCompact S) (live : S.Nonempty)
    (w : X → I → ℝ) (b : X → ℝ) (e : X → I → A → ℝ)
    (cw : ∀ i, ContinuousOn (fun t => w t i) S) (cb : ContinuousOn b S)
    (ce : ∀ i a, ContinuousOn (fun t => e t i a) S) (xs : List A) :
    ∃ t ∈ S, ∀ u ∈ S, score (w u) (b u) (e u) xs ≤ score (w t) (b t) (e t) xs := by
  sorry

theorem mixture [Fintype I] [Fintype A] (w : I → ℝ) (e : I → A → ℝ)
    (hw : Law w) (laws : ∀ i, Law (e i)) : Law (fun x => ∑ i, w i * e i x) := by
  sorry

theorem branches [Fintype A] {B : Type} [Fintype B] (e : A → ℝ) (f : B → ℝ)
    (a : Law e) (b : Law f) : Law (fun x : A × B => e x.1 * f x.2) := by
  sorry

theorem projection [Fintype I] [Fintype A] (w : I → ℝ) (b : ℝ)
    (e : I → A → ℝ) (n : ℕ) (h : Fin n → A → ℝ) :
    ∑ xs : Fin n → A, score w b e (List.ofFn xs) * ∏ k, h k (xs k) =
      mean w (paths w b (List.ofFn fun k i => ∑ a, e i a * h k a)) := by
  sorry

theorem repeat_two [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    run w p b 2 - mean w p ^ 2 = b * variance w p := by
  sorry

theorem skip_one [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    lag w p b - mean w p ^ 2 = b^2 * variance w p := by
  sorry

theorem recover [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) (mem : b ≠ 0)
    (var : variance w p ≠ 0) :
    (lag w p b - mean w p ^ 2) / (run w p b 2 - mean w p ^ 2) = b := by
  sorry

theorem recover_moments [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (N : ℕ)
    (equal : ∀ n ≤ N, run w p b n = run v q b n) :
    ∀ k ≤ N, moment w p k = moment v q k := by
  sorry

theorem all_atoms [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (N : ℕ)
    (size : Fintype.card I + Fintype.card J ≤ N+1)
    (eq : ∀ k ≤ N, moment w p k = moment v q k) (x : ℝ) : atom w p x = atom v q x := by
  sorry

theorem identify [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b c : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (var : variance w p ≠ 0)
    (N : ℕ) (n2 : 2 ≤ N) (size : Fintype.card I + Fintype.card J ≤ N+1)
    (data : ∀ n ≤ N, run w p b n = run v q c n)
    (gap : lag w p b = lag v q c) :
    b = c ∧ ∀ x, atom w p x = atom v q x := by
  sorry

theorem scaled [Fintype I] [Fintype J] (w r : I → ℝ) (v s : J → ℝ) (t u : ℝ)
    (wr : mean w r = 1) (vs : mean v s = 1)
    (atoms : ∀ x, atom w (fun i => discord (r i) t) x =
      atom v (fun j => discord (s j) u) x) :
    t = u ∧ (t ≠ 0 → ∀ y, atom w r y = atom v s y) := by
  sorry

theorem words [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b : ℝ) (N : ℕ)
    (same : ∀ k ≤ N, moment w p k = moment v q k) (xs : List Bool)
    (short : xs.length ≤ N) :
    score w b (observe p) xs = score v b (observe q) xs := by
  sorry

theorem signed {L : Type} [DecidableEq L] (S : Finset L) (z : L → ℝ)
    (unique : Set.InjOn z S) (k : ℕ) (short : k + 1 < S.card) :
    ∑ i ∈ S, z i ^ k / ∏ j ∈ S.erase i, (z i-z j) = 0 := by
  sorry

theorem pair_sign (z : Fin K × Bool → ℝ)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) (i : Fin K) (a : Bool) :
    0 < (if a then 1 else -1 : ℝ) /
      ∏ y ∈ univ.erase (i,a), (z (i,a) - z y) := by
  sorry

theorem realize {I : Type} [Fintype I] [Nonempty I] (w p : I → ℝ)
    (pos : ∀ i, 0 < w i) (ok : ∀ i, 0 < p i ∧ p i < 1/2) :
    ∃ t : ℝ, ∃ r : I → ℝ, 0 < t ∧ (∀ i, 0 < r i) ∧ mean w r = 1 ∧
      ∀ i, discord (r i) t = p i := by
  sorry

theorem indistinguishable (z : Fin K × Bool → ℝ) (hK : 0 < K)
    (unique : Function.Injective z)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) :
    ∃ w v : Fin K → ℝ, Law w ∧ Law v ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      ∀ b : ℝ, ∀ xs : List Bool, xs.length + 1 < 2*K →
        score w b (observe (fun i => z (i,false))) xs =
        score v b (observe (fun i => z (i,true))) xs := by
  sorry

theorem factorization (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (i j : ℕ) (u : I) (l : List ℝ) (left : i = 0 ↔ l = []) :
    tiledScore ρ (l ++ [F i j u]) = tiledScore ρ l * factor ρ F i j u := by
  sorry

theorem segmentation (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (rho : 0 ≤ ρ) (cap : ρ ≤ 1) (pos : ∀ i j u, i < j → 0 ≤ F i j u)
    (T : ℕ → ℝ) (h : best ρ F T) (n : ℕ) :
    IsGreatest {v | Legal ρ F n v} (T n) := by
  sorry

theorem labels [Fintype I] (ρ : ℝ) (w : I → ℝ) (L : A → I → ℝ) (n : ℕ) (xs : Fin n → A) :
    segProb ρ (segment w L) (List.ofFn xs) =
      ∑ r : Fin n → I, ρ * (1-ρ)^(n-1) * ∏ i, w (r i) * L (xs i) (r i) := by
  sorry

theorem invisible (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1)
    (f : A → ℝ) (xs : List A) (live : xs ≠ []) :
    HasSum (fun z : Fin (xs.length+1) → ℕ =>
      ρ * (1-ρ)^(xs.length + (∑ i, z i) - 1) * e^(∑ i, z i) * (xs.map f).prod)
      (visible ρ e f xs) := by
  sorry

theorem no_columns (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1) :
    HasSum (fun n : ℕ => ρ * (1-ρ)^n * e^(n+1)) (ρ * e / (1-(1-ρ)*e)) := by
  sorry

theorem marginal_dp (ρ e : ℝ) (F : ℕ → ℕ → ℝ) (V : ℕ → ℝ)
    (init : V 0 = (1-(1-ρ)*e)⁻¹)
    (recurrence : ∀ n, 0 < n → V n =
      ∑ i : Fin n, V i * ((if i.val = 0 then ρ else 1-ρ) * F i n / (1-(1-ρ)*e)))
    (n : ℕ) : V n = cuts F (marginal ρ e) n := by
  sorry

theorem exposure [Fintype I] {C : Type} [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → C × A → ℝ) (laws : ∀ i c, Law (fun x => e i (c,x))) (n : ℕ) (c : Fin n → C) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn fun k => (c k,xs k))) := by
  sorry

end StretchRatesChallenge
