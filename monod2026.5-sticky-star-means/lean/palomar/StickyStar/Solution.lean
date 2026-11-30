import StickyStar.Construction

/-! Finite-coordinate definitions; diagonal entries never enter the norm. -/
namespace StickyStarChallenge

abbrev Array (X : Type*) := X → X → ℝ
abbrev Edge (X : Type*) := {p : X × X // p.1 ≠ p.2}

instance edgeNonempty {X : Type*} [Nontrivial X] : Nonempty (Edge X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨⟨(a,b), hab⟩⟩

def Symmetric {X : Type*} (v : Array X) : Prop := ∀ a b, v a b = v b a

def Ultrametric {X : Type*} (v : Array X) : Prop :=
  Symmetric v ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    v a b ≤ max (v a c) (v b c)

noncomputable def fmax {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def fmin {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

noncomputable def oscillation {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ :=
  fmax (fun e : Edge X => v e.1.1 e.1.2) -
    fmin (fun e : Edge X => v e.1.1 e.1.2)

noncomputable def distance {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v u : Array X) : ℝ := oscillation (fun a b => v a b - u a b)

def Active {X : Type*} (r a b : X) : Prop := r ≠ a ∧ r ≠ b ∧ a ≠ b

noncomputable def tripleSum {X : Type*} [Fintype X] (f : X → X → X → ℝ) : ℝ := by
  classical
  exact ∑ r, ∑ a, ∑ b, if Active r a b then f r a b else 0

instance incidentNonempty {X : Type*} [Nontrivial X] (r : X) :
    Nonempty {x : X // x ≠ r} := by
  obtain ⟨x, hx⟩ := exists_ne r
  exact ⟨⟨x, hx⟩⟩

noncomputable def rootMin {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) (r : X) : ℝ := fmin (fun x : {x : X // x ≠ r} => v r x.1)

def triOsc (x y z : ℝ) : ℝ := max x (max y z) - min x (min y z)

noncomputable def triangleSum {X : Type*} [Fintype X] (v : Array X) : ℝ :=
  tripleSum (fun r a b => triOsc (v r a) (v r b) (v a b))

noncomputable def supportSum {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ := tripleSum (fun r a b => v a b - rootMin v r)

abbrev Family (X : Type*) := X → X → X → Array X
abbrev ScalarFamily (X : Type*) := X → X → X → ℝ

/-- Each active sample has its minimum on the designated cherry and its maximum
on every pair incident to the designated outgroup. -/
structure Extremes {X : Type*} (U : Family X) (low high : ScalarFamily X) : Prop where
  lower : ∀ r a b, Active r a b → ∀ x y, x ≠ y → low r a b ≤ U r a b x y
  upper : ∀ r a b, Active r a b → ∀ x y, x ≠ y → U r a b x y ≤ high r a b
  cherry : ∀ r a b, Active r a b → U r a b a b = low r a b
  root : ∀ r a b, Active r a b → ∀ x, x ≠ r → U r a b r x = high r a b

noncomputable def objective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (U : Family X) (w : ScalarFamily X) (v : Array X) : ℝ :=
  tripleSum (fun r a b => w r a b * (distance v (U r a b))^2)

noncomputable def coefficientError {X : Type*} [Fintype X]
    (w low high : ScalarFamily X) : ℝ :=
  tripleSum (fun r a b => |2 * w r a b * (high r a b - low r a b) - 2|)


def combHeight {n : ℕ} (r a b x : Fin n) : ℝ :=
  if x = r then 2 else if x = a ∨ x = b then 1
  else 1 + ((x.val : ℝ)+1)/((n : ℝ)+1)

def combFamily (n : ℕ) : Family (Fin n) :=
  fun r a b x y => max (combHeight r a b x) (combHeight r a b y)


variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem oscillation_zero_iff (v : Array X) :
    oscillation v = 0 ↔ ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.oscillation_zero_iff v

theorem triangles_le_support (v : Array X) (hs : Symmetric v) :
    triangleSum v ≤ 3 * supportSum v := by
  exact StickyStar.triangles_le_support v hs

theorem oscillation_le_triangles (v : Array X) (hs : Symmetric v) :
    oscillation v ≤ 2 * triangleSum v := by
  exact StickyStar.oscillation_le_triangles v hs

theorem support_coercive (v : Array X) (hs : Symmetric v) :
    oscillation v / 6 ≤ supportSum v := by
  exact StickyStar.support_coercive v hs

theorem baseline_distance (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) {r a b : X} (h : Active r a b) :
    distance (fun _ _ => 0) (U r a b) = high r a b-low r a b := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.baseline_distance U low high hU' h

theorem distance_support (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X)
    {r a b : X} (h : Active r a b) :
    high r a b-low r a b + (v a b-rootMin v r) ≤ distance v (U r a b) := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.distance_support U low high hU' v h

theorem individual_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X) {r a b : X}
    (h : Active r a b) (hw : 0 ≤ w r a b) :
    2*w r a b*(high r a b-low r a b)*(v a b-rootMin v r) ≤
      w r a b*(distance v (U r a b))^2-
      w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.individual_gap U low high w hU' v h hw

theorem robust_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (1/3-coefficientError w low high)*oscillation v ≤ objective U w v := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.robust_gap U low high w hU' hw v hs

theorem unique_star (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v)
    (hbest : objective U w v ≤ objective U w (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.unique_star U low high w hU' hw herr v hs hbest

theorem approximate_mean_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v) (ε : ℝ)
    (hnear : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(1/3-coefficientError w low high) := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.approximate_mean_error U low high w hU' hw herr v hs ε hnear

theorem comb_height_root {n : ℕ} (r a b : Fin n) : combHeight r a b r = 2 := by
  exact StickyStar.comb_height_root r a b

theorem comb_height_cherry {n : ℕ} {r a b : Fin n} (h : Active r a b) :
    combHeight r a b a = 1 ∧ combHeight r a b b = 1 := by
  exact StickyStar.comb_height_cherry h

theorem comb_height_interior {n : ℕ} (r a b x : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b) :
    1 < combHeight r a b x ∧ combHeight r a b x < 2 := by
  exact StickyStar.comb_height_interior r a b x hxr hxa hxb

theorem comb_height_injective {n : ℕ} (r a b x y : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyr : y ≠ r) (hya : y ≠ a) (hyb : y ≠ b)
    (heq : combHeight r a b x = combHeight r a b y) : x = y := by
  exact StickyStar.comb_height_injective r a b x y hxr hxa hxb hyr hya hyb heq

theorem comb_ultrametric (n : ℕ) (r a b : Fin n) :
    Ultrametric (combFamily n r a b) := by
  exact StickyStar.comb_ultrametric n r a b

theorem comb_extremes (n : ℕ) :
    Extremes (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2) := by
  have hU := StickyStar.comb_extremes n
  exact ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩

theorem explicit_gap (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v) :
    objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0) + oscillation v/3 ≤
      objective (combFamily n) (fun _ _ _ => 1) v := by
  exact StickyStar.explicit_gap n v hs

theorem explicit_unique_star (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v)
    (hbest : objective (combFamily n) (fun _ _ _ => 1) v ≤
      objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.explicit_unique_star n v hs hbest

end StickyStarChallenge
