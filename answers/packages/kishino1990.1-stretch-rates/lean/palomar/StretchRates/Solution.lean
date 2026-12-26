module
public import StretchRates.Exposure
public section

namespace StretchRatesChallenge
open StretchRates Finset
open scoped Classical
variable {I J A V : Type} {K : ℕ}

theorem report_law [Fintype A] [Fintype V] (g : Bool ⊕ V → ℝ) (a : A → ℝ)
    (G : Law g) (H : Law a) : Law (report g a) :=
  StretchRates.report_law g a G H

theorem report_test [Fintype A] [Fintype V] (g : Bool ⊕ V → ℝ) (a : A → ℝ) (v : V → ℝ) :
    ∑ x, report g a x * Sum.elim (fun _ => 0) v x =
    ∑ y, g y * Sum.elim (fun _ => 0) v y :=
  StretchRates.report_test g a v

theorem binary_law (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Bool) :
    Law (binary r t x) :=
  StretchRates.binary_law r t hr ht x

theorem series (r t u : ℝ) (x z : Bool) :
    ∑ y, binary r t x y * binary r u y z = binary r (t+u) x z :=
  StretchRates.series r t u x z

theorem pair_rate (r t u : ℝ) (x : Bool) :
    ∑ y, binary r t x y * binary r u x (!y) = discord r (t+u) :=
  StretchRates.pair_rate r t u x

theorem invert (r t : ℝ) : -Real.log (1-2*discord r t) = r*t :=
  StretchRates.invert r t

theorem switch_law [Fintype I] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (i : I) : Law (switch w b i) :=
  StretchRates.switch_law w b hw lo hi i

theorem push [Fintype I] (w p x : I → ℝ) (b : ℝ) (j : I) :
    update w b p x j = ∑ i, p i * x i * switch w b i j :=
  StretchRates.push w p x b j

theorem forward_exact [Fintype I] (w : I → ℝ) (b : ℝ) (p : I → ℝ) (xs : List (I → ℝ)) :
    forward w b p xs = mean p (paths w b xs) :=
  StretchRates.forward_exact w b p xs

theorem match_model [Fintype I] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (a : A → ℝ) (xs : List A) :
    score w b (fun _ => a) xs = (xs.map a).prod :=
  StretchRates.match_model w b hw a xs

theorem normalized [Fintype I] [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → A → ℝ) (laws : ∀ i, Law (e i)) (n : ℕ) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn xs)) :=
  StretchRates.normalized w b hw lo hi e laws n

theorem maximum [Fintype I] {X : Type} [TopologicalSpace X] (S : Set X)
    (compact : IsCompact S) (live : S.Nonempty)
    (w : X → I → ℝ) (b : X → ℝ) (e : X → I → A → ℝ)
    (cw : ∀ i, ContinuousOn (fun t => w t i) S) (cb : ContinuousOn b S)
    (ce : ∀ i a, ContinuousOn (fun t => e t i a) S) (xs : List A) :
    ∃ t ∈ S, ∀ u ∈ S, score (w u) (b u) (e u) xs ≤ score (w t) (b t) (e t) xs :=
  StretchRates.maximum S compact live w b e cw cb ce xs

theorem mixture [Fintype I] [Fintype A] (w : I → ℝ) (e : I → A → ℝ)
    (hw : Law w) (laws : ∀ i, Law (e i)) : Law (fun x => ∑ i, w i * e i x) :=
  StretchRates.mixture w e hw laws

theorem branches [Fintype A] {B : Type} [Fintype B] (e : A → ℝ) (f : B → ℝ)
    (a : Law e) (b : Law f) : Law (fun x : A × B => e x.1 * f x.2) :=
  StretchRates.branches e f a b

theorem projection [Fintype I] [Fintype A] (w : I → ℝ) (b : ℝ)
    (e : I → A → ℝ) (n : ℕ) (h : Fin n → A → ℝ) :
    ∑ xs : Fin n → A, score w b e (List.ofFn xs) * ∏ k, h k (xs k) =
      mean w (paths w b (List.ofFn fun k i => ∑ a, e i a * h k a)) :=
  StretchRates.projection w b e n h

theorem repeat_two [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    run w p b 2 - mean w p ^ 2 = b * variance w p :=
  StretchRates.repeat_two w p b hw

theorem skip_one [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    lag w p b - mean w p ^ 2 = b^2 * variance w p :=
  StretchRates.skip_one w p b hw

theorem recover [Fintype I] (w p : I → ℝ) (b : ℝ) (hw : Law w) (mem : b ≠ 0)
    (var : variance w p ≠ 0) :
    (lag w p b - mean w p ^ 2) / (run w p b 2 - mean w p ^ 2) = b :=
  StretchRates.recover w p b hw mem var

theorem recover_moments [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (N : ℕ)
    (equal : ∀ n ≤ N, run w p b n = run v q b n) :
    ∀ k ≤ N, moment w p k = moment v q k :=
  StretchRates.recover_moments w p v q b hw hv mem N equal

theorem all_atoms [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (N : ℕ)
    (size : Fintype.card I + Fintype.card J ≤ N+1)
    (eq : ∀ k ≤ N, moment w p k = moment v q k) (x : ℝ) : atom w p x = atom v q x :=
  StretchRates.all_atoms w p v q N size eq x

theorem identify [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b c : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (var : variance w p ≠ 0)
    (N : ℕ) (n2 : 2 ≤ N) (size : Fintype.card I + Fintype.card J ≤ N+1)
    (data : ∀ n ≤ N, run w p b n = run v q c n)
    (gap : lag w p b = lag v q c) :
    b = c ∧ ∀ x, atom w p x = atom v q x :=
  StretchRates.identify w p v q b c hw hv mem var N n2 size data gap

theorem scaled [Fintype I] [Fintype J] (w r : I → ℝ) (v s : J → ℝ) (t u : ℝ)
    (wr : mean w r = 1) (vs : mean v s = 1)
    (atoms : ∀ x, atom w (fun i => discord (r i) t) x =
      atom v (fun j => discord (s j) u) x) :
    t = u ∧ (t ≠ 0 → ∀ y, atom w r y = atom v s y) :=
  StretchRates.scaled w r v s t u wr vs atoms

theorem words [Fintype I] [Fintype J] (w p : I → ℝ) (v q : J → ℝ) (b : ℝ) (N : ℕ)
    (same : ∀ k ≤ N, moment w p k = moment v q k) (xs : List Bool)
    (short : xs.length ≤ N) :
    score w b (observe p) xs = score v b (observe q) xs :=
  StretchRates.words w p v q b N same xs short

theorem signed {L : Type} [DecidableEq L] (S : Finset L) (z : L → ℝ)
    (unique : Set.InjOn z S) (k : ℕ) (short : k + 1 < S.card) :
    ∑ i ∈ S, z i ^ k / ∏ j ∈ S.erase i, (z i-z j) = 0 :=
  StretchRates.signed S z unique k short

theorem pair_sign (z : Fin K × Bool → ℝ)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) (i : Fin K) (a : Bool) :
    0 < (if a then 1 else -1 : ℝ) /
      ∏ y ∈ univ.erase (i,a), (z (i,a) - z y) :=
  StretchRates.pair_sign z ordered sep i a

theorem realize {I : Type} [Fintype I] [Nonempty I] (w p : I → ℝ)
    (pos : ∀ i, 0 < w i) (ok : ∀ i, 0 < p i ∧ p i < 1/2) :
    ∃ t : ℝ, ∃ r : I → ℝ, 0 < t ∧ (∀ i, 0 < r i) ∧ mean w r = 1 ∧
      ∀ i, discord (r i) t = p i :=
  StretchRates.realize w p pos ok

theorem indistinguishable (z : Fin K × Bool → ℝ) (hK : 0 < K)
    (unique : Function.Injective z)
    (ordered : ∀ i, z (i,false) < z (i,true))
    (sep : ∀ i j, i < j → z (i,true) < z (j,false)) :
    ∃ w v : Fin K → ℝ, Law w ∧ Law v ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      ∀ b : ℝ, ∀ xs : List Bool, xs.length + 1 < 2*K →
        score w b (observe (fun i => z (i,false))) xs =
        score v b (observe (fun i => z (i,true))) xs :=
  StretchRates.indistinguishable z hK unique ordered sep

theorem factorization (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (i j : ℕ) (u : I) (l : List ℝ) (left : i = 0 ↔ l = []) :
    tiledScore ρ (l ++ [F i j u]) = tiledScore ρ l * factor ρ F i j u :=
  StretchRates.factorization ρ F i j u l left

theorem segmentation (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (rho : 0 ≤ ρ) (cap : ρ ≤ 1) (pos : ∀ i j u, i < j → 0 ≤ F i j u)
    (T : ℕ → ℝ) (h : best ρ F T) (n : ℕ) :
    IsGreatest {v | Legal ρ F n v} (T n) :=
  StretchRates.segmentation ρ F rho cap pos T h n

theorem labels [Fintype I] (ρ : ℝ) (w : I → ℝ) (L : A → I → ℝ) (n : ℕ) (xs : Fin n → A) :
    segProb ρ (segment w L) (List.ofFn xs) =
      ∑ r : Fin n → I, ρ * (1-ρ)^(n-1) * ∏ i, w (r i) * L (xs i) (r i) :=
  StretchRates.labels ρ w L n xs

theorem invisible (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1)
    (f : A → ℝ) (xs : List A) (live : xs ≠ []) :
    HasSum (fun z : Fin (xs.length+1) → ℕ =>
      ρ * (1-ρ)^(xs.length + (∑ i, z i) - 1) * e^(∑ i, z i) * (xs.map f).prod)
      (visible ρ e f xs) :=
  StretchRates.invisible ρ e hr cap lo hi f xs live

theorem no_columns (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1) :
    HasSum (fun n : ℕ => ρ * (1-ρ)^n * e^(n+1)) (ρ * e / (1-(1-ρ)*e)) :=
  StretchRates.no_columns ρ e hr cap lo hi

theorem marginal_dp (ρ e : ℝ) (F : ℕ → ℕ → ℝ) (V : ℕ → ℝ)
    (init : V 0 = (1-(1-ρ)*e)⁻¹)
    (recurrence : ∀ n, 0 < n → V n =
      ∑ i : Fin n, V i * ((if i.val = 0 then ρ else 1-ρ) * F i n / (1-(1-ρ)*e)))
    (n : ℕ) : V n = cuts F (marginal ρ e) n :=
  StretchRates.marginal_dp ρ e F V init recurrence n

theorem exposure [Fintype I] {C : Type} [Fintype A] (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (e : I → C × A → ℝ) (laws : ∀ i c, Law (fun x => e i (c,x))) (n : ℕ) (c : Fin n → C) :
    Law (fun xs : Fin n → A => score w b e (List.ofFn fun k => (c k,xs k))) :=
  StretchRates.exposure w b hw lo hi e laws n c

end StretchRatesChallenge
