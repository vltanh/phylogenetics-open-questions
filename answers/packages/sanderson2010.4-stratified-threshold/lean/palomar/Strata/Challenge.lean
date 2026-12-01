module
public import Mathlib
public section

namespace Strata

abbrev Word := Fin 3 → Bool
abbrev Matrix (n k : ℕ) := Fin k → Fin n → Bool

/-- Every four-way taxon colouring has at least r independent locus coordinates
that include a taxon of each colour. -/
noncomputable def Good {n k : ℕ} (M : Matrix n k) (r : ℕ) : Prop :=
  ∀ f : Fin n → Fin 4, Function.Surjective f →
    r ≤ (Finset.univ.filter (fun i : Fin k => ∀ a : Fin 4,
      ∃ x : Fin n, f x = a ∧ M i x = true)).card

noncomputable def Triples {n k : ℕ} (M : Matrix n k) (r : ℕ) : Prop :=
  ∀ u : Fin 3 → Fin n, Function.Injective u →
    r ≤ (Finset.univ.filter (fun i : Fin k => ∀ a, M i (u a) = true)).card

def IntersectFour {n k : ℕ} (M : Matrix n k) : Prop :=
  ∀ z : Fin 4 → Fin k, Function.Injective z → ∃ x : Fin n, ∀ j, M (z j) x = true

def bern (p : ℝ) (b : Bool) := if b then p else 1-p

noncomputable def success {n d : ℕ} (k r : ℕ) (g : Fin n → Fin d) (p : Fin d → ℝ) : ℝ := by
  classical
  exact ∑ M : Matrix n k, if Good M r then ∏ i : Fin k, ∏ x : Fin n, bern (p (g x)) (M i x) else 0

def size {n d : ℕ} (g : Fin n → Fin d) (a : Fin d) : ℕ :=
  (Finset.univ.filter (fun x => g x = a)).card

def Interior {d : ℕ} (p : Fin d → ℝ) := ∀ a, 0 < p a ∧ p a < 1

def Growth {d : ℕ} (g : (n : ℕ) → Fin n → Fin d) (a : Fin d → ℝ) : Prop :=
  ∀ j, 0 < a j ∧ a j ≤ 1 ∧ Filter.Tendsto
    (fun n : ℕ => Real.log (size (g n) j : ℝ) / Real.log (n : ℝ))
    Filter.atTop (nhds (a j))

def law {d : ℕ} (p : Fin d → ℝ) (t : Fin 3 → Fin d) (w : Word) : ℝ :=
  ∏ j : Fin 3, bern (p (t j)) (w j)

def Avoid (Q : Word → ℝ) := (∀ w, 0 ≤ Q w) ∧ (∑ w, Q w) = 1 ∧ Q (fun _ => true) = 0

def proj (Q : Word → ℝ) (J : Finset (Fin 3)) (w : Word) : ℝ :=
  ∑ v : Word, if ∀ j ∈ J, v j = w j then Q v else 0

noncomputable def divProj (Q P : Word → ℝ) (J : Finset (Fin 3)) : ℝ :=
  ∑ w : Word, Q w * Real.log (proj Q J w / proj P J w)

noncomputable def cost {d : ℕ} (p a : Fin d → ℝ) (t : Fin 3 → Fin d) (Q : Word → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ J : Finset (Fin 3), J.Nonempty ∧
    v = divProj Q (law p t) J / ∑ j ∈ J, a (t j)}

noncomputable def threshold {d : ℕ} (p a : Fin d → ℝ) : ℝ :=
  (sInf {v : ℝ | ∃ (t : Fin 3 → Fin d) (Q : Word → ℝ), Avoid Q ∧ v = cost p a t Q})⁻¹

def hist {k : ℕ} (words : Fin k → Word) (w : Word) : ℕ :=
  (Finset.univ.filter (fun i => words i = w)).card

noncomputable def projectedTypeMass {k d : ℕ} (p : Fin d → ℝ) (t : Fin 3 → Fin d)
    (Q : Word → ℕ) (J : Finset (Fin 3)) : ℝ := by
  classical
  exact ∑ words : Fin k → Word, if ∀ w : Word,
      proj (fun v => (hist words v : ℝ)) J w = proj (fun v => (Q v : ℝ)) J w then
      ∏ i : Fin k, law p t (words i) else 0

noncomputable def finiteBound {n d : ℕ} (k r : ℕ) (g : Fin n → Fin d) (p : Fin d → ℝ) : ℝ := by
  classical
  let empirical := (Finset.univ : Finset (Fin k → Word)).image (fun ws => hist ws)
  exact (k.choose 4 : ℝ) * (∏ x : Fin n, (1-p (g x)^4)) +
    ∑ t : Fin 3 → Fin d, ∑ Q ∈ empirical.filter (fun q => q (fun _ => true) < r),
      sInf {v : ℝ | ∃ J : Finset (Fin 3), J.Nonempty ∧
        v = (∏ j ∈ J, (size g (t j) : ℝ)) * projectedTypeMass (k := k) p t Q J}

end Strata

namespace StrataChallenge
open Strata

theorem cut_necessity {n k r : ℕ} (hn : 4 ≤ n) (M : Matrix n k) (h : Good M r) :
    Triples M r := by
  sorry

theorem cut_sufficiency {n k r : ℕ} (M : Matrix n k) (hi : IntersectFour M) (ht : Triples M r) :
    Good M r := by
  sorry

theorem finite_filter {n d k r : ℕ} (hn : 4 ≤ n) (hk : 0 < k) (hr : 0 < r)
    (g : Fin n → Fin d) (p : Fin d → ℝ) (hp : Interior p) :
    1 - success k r g p ≤ finiteBound k r g p := by
  sorry

theorem sharp_threshold {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (p a : Fin d → ℝ)
    (g : (n : ℕ) → Fin n → Fin d) (k : ℕ → ℕ) (c : ℝ)
    (hp : Interior p) (ha : Growth g a) (hc : 0 < c)
    (hk : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds c)) :
    (c < threshold p a → Filter.Tendsto (fun n => success (k n) r (g n) p) Filter.atTop (nhds 0)) ∧
    (threshold p a < c → Filter.Tendsto (fun n => success (k n) r (g n) p) Filter.atTop (nhds 1)) := by
  sorry

theorem homogeneous (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    threshold (fun _ : Fin 1 => p) (fun _ => 1) = 3 / (-Real.log (1-p^3)) := by
  sorry

theorem rare_strata (g : (n : ℕ) → Fin n → Fin 2)
    (hg : Growth g (fun a => if a = 0 then (1 : ℝ)/1000 else 1))
    (k : ℕ → ℕ)
    (hk : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 60)) :
    Filter.Tendsto (fun n => success (k n) 1 (g n)
      (fun a => if a = 0 then (1 : ℝ)/10 else 9/10)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => ((size (g n) 0).choose 2 : ℝ) * size (g n) 1 *
      ((991 : ℝ)/1000)^(k n)) Filter.atTop Filter.atTop := by
  sorry

end StrataChallenge
