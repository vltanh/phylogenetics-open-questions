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
