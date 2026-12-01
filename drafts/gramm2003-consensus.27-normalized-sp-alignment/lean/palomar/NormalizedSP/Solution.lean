import Mathlib

/-! Generated full proof-source replay; run scripts/sync_submission.py. -/

/- Source module: Defs -/

/-! Canonical definitions. The Palomar Challenge receives this block verbatim. -/
namespace NormalizedSPChallenge

def crossCost {R : Type*} (d : R → R → ℕ) (xs ys : List R) : ℕ :=
  (xs.map fun x => (ys.map (d x)).sum).sum

def pairCost {R : Type*} (d : R → R → ℕ) : List R → ℕ
  | [] => 0
  | x :: xs => (xs.map (d x)).sum + pairCost d xs

def discrete {A : Type*} [DecidableEq A] (a b : A) : ℕ := if a = b then 0 else 1

def columnCost {A : Type*} [DecidableEq A] (c : List A) : ℕ :=
  pairCost discrete c

def Nonconstant {A : Type*} (c : List A) : Prop :=
  ∃ x ∈ c, ∃ y ∈ c, x ≠ y

def hamming {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : ℕ := ∑ i, discrete (a i) (b i)

/-- Each duplicate class is replaced by copies of one of its existing rows. -/
inductive Synchronized {R : Type*} : List (List R) → List R → Prop
  | nil : Synchronized [] []
  | cons {g : List R} {gs : List (List R)} {x : R} {ys : List R}
      (hx : x ∈ g) (hrest : Synchronized gs ys) :
      Synchronized (g :: gs) (List.replicate g.length x ++ ys)

def mass (ws : List ℕ) : ℕ := ws.sum

def interMass : List ℕ → ℕ
  | [] => 0
  | w :: ws => w * ws.sum + interMass ws

def expand {R : Type*} : List (ℕ × R) → List R
  | [] => []
  | (w, x) :: xs => List.replicate w x ++ expand xs

def weightedCost {R : Type*} (d : R → R → ℕ) : List (ℕ × R) → ℕ
  | [] => 0
  | (w, x) :: xs =>
      w * (xs.map fun z => z.1 * d x z.2).sum + weightedCost d xs

/-- A two-row projection of a lattice move; the two bits record advancement. -/
structure DriftStep where
  left : ℕ
  right : ℕ
  cost : ℕ

def drift (xs : List DriftStep) : ℤ :=
  (xs.map fun x => (x.left : ℤ) - x.right).sum

def traceCost (xs : List DriftStep) : ℕ := (xs.map DriftStep.cost).sum

def LegalStep (m : ℕ) (s : DriftStep) : Prop :=
  s.left ≤ 1 ∧ s.right ≤ 1 ∧ (s.left ≠ s.right → m - 1 ≤ s.cost)

def best (cap : ℕ) : List ℕ → ℕ
  | [] => cap
  | x :: xs => min x (best cap xs)

/-- A finite transition graph. In the application its states are banded prefixes;
    its outgoing list contains exactly the legal nonempty advancement masks. -/
structure FiniteProblem (S : Type*) where
  terminal : S → Bool
  moves : S → List (ℕ × S)

def bellman {S : Type*} (P : FiniteProblem S) (cap : ℕ) : ℕ → S → ℕ
  | 0, s => if P.terminal s then 0 else cap
  | fuel + 1, s =>
      if P.terminal s then 0 else
      best cap ((P.moves s).map fun e => e.1 + bellman P cap fuel e.2)

/-- Literal finite paths in the supplied graph, with exact cost and move count. -/
inductive Path {S : Type*} (P : FiniteProblem S) : S → ℕ → ℕ → Prop
  | stop {s : S} (h : P.terminal s = true) : Path P s 0 0
  | step {s t : S} {c k n : ℕ} (hn : P.terminal s = false)
      (hmove : (c, t) ∈ P.moves s) (tail : Path P t k n) :
      Path P s (c + k) (n + 1)

end NormalizedSPChallenge

/- Source module: Synchronization -/

namespace NormalizedSPChallenge

variable {R : Type*} (d : R → R → ℕ)

theorem cross_append_left (a b c : List R) :
    crossCost d (a ++ b) c = crossCost d a c + crossCost d b c := by
  simp [crossCost, List.map_append, List.sum_append]

theorem cross_append_right (a b c : List R) :
    crossCost d a (b ++ c) = crossCost d a b + crossCost d a c := by
  induction a with
  | nil => simp [crossCost]
  | cons x xs ih =>
      simp only [crossCost, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append] at *
      omega

theorem cross_symmetric (hs : ∀ x y, d x y = d y x) (a b : List R) :
    crossCost d a b = crossCost d b a := by
  induction a with
  | nil => simp [crossCost]
  | cons x xs ih =>
      rw [show x :: xs = [x] ++ xs from rfl,
        cross_append_left, cross_append_right, ih]
      congr 1
      simp [crossCost, hs]

theorem pair_append (a b : List R) :
    pairCost d (a ++ b) = pairCost d a + pairCost d b + crossCost d a b := by
  induction a with
  | nil => simp [pairCost, crossCost]
  | cons x xs ih =>
      simp only [List.cons_append, pairCost, List.map_append, List.sum_append,
        crossCost, List.map_cons, List.sum_cons] at *
      omega

theorem pair_replicate (hz : ∀ x, d x x = 0) (n : ℕ) (x : R) :
    pairCost d (List.replicate n x) = 0 := by
  induction n with
  | zero => simp [pairCost]
  | succ n ih => simp [List.replicate_succ, pairCost, hz, ih]

theorem cross_replicate (n : ℕ) (x : R) (a : List R) :
    crossCost d (List.replicate n x) a = n * (a.map (d x)).sum := by
  simp [crossCost]

theorem exists_minimum (f : R → ℕ) (xs : List R) (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      by_cases ht : xs = []
      · subst xs
        exact ⟨x, by simp, by simp⟩
      · obtain ⟨z, hz, hmin⟩ := ih ht
        by_cases hxz : f x ≤ f z
        · refine ⟨x, by simp, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · exact hxz.trans (hmin y hy)
        · refine ⟨z, by simp [hz], ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact hmin y hy

theorem length_mul_le_sum (f : R → ℕ) (a : ℕ) (xs : List R)
    (h : ∀ x ∈ xs, a ≤ f x) : xs.length * a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith

/-- Copying one representative of a class never needs to increase total cost.
    The preceding and following rows are entirely arbitrary and remain fixed. -/
theorem synchronize_one (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (pre g post : List R) (hne : g ≠ []) :
    ∃ x ∈ g, pairCost d (pre ++ List.replicate g.length x ++ post) ≤
      pairCost d (pre ++ g ++ post) := by
  let f : R → ℕ := fun x => ((pre ++ post).map (d x)).sum
  obtain ⟨x, hx, hmin⟩ := exists_minimum f g hne
  have havg := length_mul_le_sum f (f x) g hmin
  have hc : crossCost d (List.replicate g.length x) (pre ++ post) ≤
      crossCost d g (pre ++ post) := by
    simpa [cross_replicate, crossCost, f] using havg
  refine ⟨x, hx, ?_⟩
  have hcg := cross_symmetric d hs pre g
  have hcr := cross_symmetric d hs pre (List.replicate g.length x)
  simp only [cross_append_right] at hc
  simp only [pair_append, cross_append_left, pair_replicate d hz]
  omega

/-- Full duplicate synchronization by a finite sequence of actual row copies. -/
theorem synchronize_all (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (groups : List (List R))
    (hne : ∀ g ∈ groups, g ≠ []) (pre : List R) :
    ∃ out, Synchronized groups out ∧
      pairCost d (pre ++ out) ≤ pairCost d (pre ++ groups.flatten) := by
  induction groups generalizing pre with
  | nil => exact ⟨[], Synchronized.nil, by simp⟩
  | cons g gs ih =>
      obtain ⟨x, hx, hone⟩ := synchronize_one d hs hz pre g gs.flatten
        (hne g (by simp))
      obtain ⟨ys, hys, hcost⟩ := ih (fun z hz => hne z (by simp [hz]))
        (pre ++ List.replicate g.length x)
      refine ⟨List.replicate g.length x ++ ys, Synchronized.cons hx hys, ?_⟩
      simp only [List.flatten_cons, List.append_assoc] at *
      exact hcost.trans hone

theorem map_constant {W : Type*} (decode : R → W) (g : List R) (x : R)
    (hall : ∀ y ∈ g, decode y = decode x) :
    g.map decode = List.replicate g.length (decode x) := by
  induction g with
  | nil => simp
  | cons y ys ih =>
      simp [hall y (by simp), ih (fun z hz => hall z (by simp [hz])),
        List.replicate_succ]

/-- A synchronized witness spells exactly the same input words, in the same order. -/
theorem synchronized_preserves_input {W : Type*} (decode : R → W)
    {groups : List (List R)} {out : List R} (h : Synchronized groups out)
    (hall : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decode x = decode y) :
    out.map decode = groups.flatten.map decode := by
  induction h with
  | nil => simp
  | @cons g gs x ys hx hrest ih =>
      have hg := map_constant decode g x
        (fun y hy => hall g (by simp) y hy x hx)
      have ht := ih (fun z hz => hall z (by simp [hz]))
      simp [List.flatten_cons, List.map_append, ht, hg]

theorem hamming_symmetric {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : hamming a b = hamming b a := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [discrete, eq_comm]

theorem hamming_zero {A : Type*} [DecidableEq A] {n : ℕ}
    (a : Fin n → A) : hamming a a = 0 := by simp [hamming, discrete]

theorem hamming_eq_zero_iff {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : hamming a b = 0 ↔ a = b := by
  constructor
  · intro h
    funext i
    have hz : discrete (a i) (b i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (by simp)
    simpa [discrete] using hz
  · rintro rfl
    exact hamming_zero a

end NormalizedSPChallenge

/- Source module: Bounds -/

namespace NormalizedSPChallenge

theorem mem_le_sum_map {A : Type*} (f : A → ℕ) {x : A} {xs : List A}
    (h : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have ht := ih h
        simp only [List.map_cons, List.sum_cons]
        omega

theorem sum_map_one {A : Type*} (f : A → ℕ) (xs : List A)
    (h : ∀ x ∈ xs, f x = 1) : (xs.map f).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]

/-- The exact column threshold responsible for the normalized parameter. -/
theorem nonconstant_column_lower {A : Type*} [DecidableEq A]
    (c : List A) (h : Nonconstant c) : c.length - 1 ≤ columnCost c := by
  induction c with
  | nil => simpa [Nonconstant] using h
  | cons a xs ih =>
      by_cases ht : Nonconstant xs
      · obtain ⟨x, hx, y, hy, hxy⟩ := ht
        have hpos : 1 ≤ (xs.map (discrete a)).sum := by
          by_cases hax : a = x
          · have hay : a ≠ y := by simpa [hax] using hxy
            simpa [discrete, hay] using mem_le_sum_map (discrete a) hy
          · simpa [discrete, hax] using mem_le_sum_map (discrete a) hx
        have hn : 0 < xs.length := List.length_pos_iff.mpr (by
          intro he
          simp [he] at hx)
        have hb := ih ⟨x, hx, y, hy, hxy⟩
        simp only [List.length_cons, Nat.add_sub_cancel, columnCost, pairCost] at *
        omega
      · have hb : ∃ b ∈ xs, a ≠ b := by
          obtain ⟨x, hx, y, hy, hxy⟩ := h
          rcases List.mem_cons.mp hx with hxa | hx
          · subst x
            rcases List.mem_cons.mp hy with hya | hy
            · exact (hxy hya.symm).elim
            · exact ⟨y, hy, hxy⟩
          · rcases List.mem_cons.mp hy with hya | hy
            · subst y
              exact ⟨x, hx, Ne.symm hxy⟩
            · exact (ht ⟨x, hx, y, hy, hxy⟩).elim
        obtain ⟨b, hb, hab⟩ := hb
        have hall : ∀ y ∈ xs, discrete a y = 1 := by
          intro y hy
          have hay : a ≠ y := by
            intro he
            apply ht
            exact ⟨y, hy, b, hb, by simpa [← he] using hab⟩
          simp [discrete, hay]
        have hs := sum_map_one (discrete a) xs hall
        simp only [List.length_cons, Nat.add_sub_cancel, columnCost, pairCost]
        omega

theorem positive_mass (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      have hw := h w (by simp)
      have ht := ih (fun z hz => h z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons]
      omega

/-- Exact extremal lower bound; all weights are arbitrary positive integers. -/
theorem interclass_sharp_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    (2 : ℤ) * interMass ws ≥
      ((ws.length : ℤ) - 1) * (2 * (ws.sum : ℤ) - ws.length) := by
  induction ws with
  | nil => simp [interMass]
  | cons w ws ih =>
      have hw : (1 : ℤ) ≤ w := by exact_mod_cast h w (by simp)
      have hs : (ws.length : ℤ) ≤ ws.sum := by
        exact_mod_cast positive_mass ws (fun z hz => h z (by simp [hz]))
      have hi := ih (fun z hz => h z (by simp [hz]))
      have hprod : 0 ≤ ((w : ℤ) - 1) * ((ws.sum : ℤ) - ws.length) :=
        mul_nonneg (by omega) (by omega)
      simp only [interMass, List.length_cons, List.sum_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
      nlinarith

theorem interclass_linear_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w)
    (hq : 2 ≤ ws.length) : ws.length * (ws.sum - 1) ≤ 2 * interMass ws := by
  have hs := positive_mass ws h
  have hstrong := interclass_sharp_lower ws h
  have hprod : (0 : ℤ) ≤ ((ws.length : ℤ) - 2) * ((ws.sum : ℤ) - ws.length) :=
    mul_nonneg (by omega) (by omega)
  have hsum : 1 ≤ ws.sum := by omega
  have hcast : ((ws.sum - 1 : ℕ) : ℤ) = (ws.sum : ℤ) - 1 := by omega
  have hh : (ws.length : ℤ) * (ws.sum - 1 : ℕ) ≤ 2 * interMass ws := by
    rw [hcast]
    nlinarith
  exact_mod_cast hh

theorem class_bound (q m K : ℕ) (hm : 2 ≤ m)
    (h : q * (m - 1) ≤ 2 * K) : q ≤ 2 * (K / (m - 1)) + 1 := by
  have hd : 0 < m - 1 := by omega
  have hrem := Nat.mod_lt K hd
  have hdecomp := Nat.mod_add_div K (m - 1)
  have hlt : K < (K / (m - 1) + 1) * (m - 1) := by nlinarith
  by_contra hbad
  have hq : 2 * (K / (m - 1) + 1) ≤ q := by omega
  have hmultip := Nat.mul_le_mul_right (m - 1) hq
  nlinarith

theorem single_heavy_interMass (q a : ℕ) :
    2 * interMass ((a + 1) :: List.replicate q 1) =
      q * (2 * a + q + 1) := by
  have hones : ∀ n, 2 * interMass (List.replicate n 1) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp [interMass]
    | succ n ih =>
        simp only [List.replicate_succ, interMass, List.sum_replicate,
          nsmul_eq_mul, Nat.mul_one, one_mul]
        cases n with
        | zero => simp [interMass]
        | succ n => simp only [Nat.add_sub_cancel] at *; nlinarith
  simp only [interMass, List.sum_replicate, nsmul_eq_mul, Nat.mul_one]
  have ho := hones q
  cases q with
  | zero => simp [interMass]
  | succ q => simp only [Nat.add_sub_cancel] at *; nlinarith

/-- Accumulation of the local column bound controls every pair of prefix positions. -/
theorem drift_lower (m : ℕ) (xs : List DriftStep)
    (h : ∀ s ∈ xs, LegalStep m s) :
    (m - 1 : ℕ) * (drift xs).natAbs ≤ traceCost xs := by
  induction xs with
  | nil => simp [drift, traceCost]
  | cons s xs ih =>
      obtain ⟨hl, hr, hc⟩ := h s (by simp)
      have ht := ih (fun t ht => h t (by simp [ht]))
      have htriangle : ((s.left : ℤ) - s.right + drift xs).natAbs ≤
          ((s.left : ℤ) - s.right).natAbs + (drift xs).natAbs :=
        Int.natAbs_add_le _ _
      by_cases he : s.left = s.right
      · simp only [drift, List.map_cons, List.sum_cons, he, sub_self,
          zero_add, traceCost] at *
        omega
      · have hone : ((s.left : ℤ) - s.right).natAbs = 1 := by
          have hlv : s.left = 0 ∨ s.left = 1 := by omega
          have hrv : s.right = 0 ∨ s.right = 1 := by omega
          rcases hlv with hlv | hlv <;> rcases hrv with hrv | hrv
          · exact (he (hlv.trans hrv.symm)).elim
          · norm_num [hlv, hrv]
          · norm_num [hlv, hrv]
          · exact (he (hlv.trans hrv.symm)).elim
        have hb := hc he
        rw [hone] at htriangle
        have hm := Nat.mul_le_mul_left (m - 1) htriangle
        simp only [drift, List.map_cons, List.sum_cons, traceCost] at *
        nlinarith

theorem prefix_band (m K : ℕ) (hm : 2 ≤ m) (pre post : List DriftStep)
    (h : ∀ s ∈ pre ++ post, LegalStep m s)
    (hcost : traceCost (pre ++ post) ≤ K) :
    (drift pre).natAbs ≤ K / (m - 1) := by
  have hb := drift_lower m pre (fun s hs => h s (by simp [hs]))
  have hp : traceCost pre ≤ K := by
    simp only [traceCost, List.map_append, List.sum_append] at hcost ⊢
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < m - 1)).mpr
  simpa [Nat.mul_comm] using hb.trans hp

end NormalizedSPChallenge

/- Source module: Bellman -/

namespace NormalizedSPChallenge

theorem best_le_iff (cap k : ℕ) (hk : k < cap) (xs : List ℕ) :
    best cap xs ≤ k ↔ ∃ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp [best]; omega
  | cons x xs ih =>
      simp only [best, min_le_iff, List.mem_cons, exists_eq_or_imp]
      exact or_congr Iff.rfl ih

/-- Exact correctness of the capped finite Bellman recurrence, including dead ends. -/
theorem bellman_correct {S : Type*} (P : FiniteProblem S) (cap fuel k : ℕ)
    (hk : k < cap) (s : S) :
    bellman P cap fuel s ≤ k ↔ ∃ c n, Path P s c n ∧ c ≤ k ∧ n ≤ fuel := by
  induction fuel generalizing s k with
  | zero =>
      by_cases ht : P.terminal s = true
      · simp only [bellman, ht, Bool.true_eq, ↓reduceIte]
        constructor
        · intro _
          exact ⟨0, 0, Path.stop ht, Nat.zero_le _, le_rfl⟩
        · intro _
          exact Nat.zero_le _
      · have hf : P.terminal s = false := by cases h : P.terminal s <;> simp_all
        simp only [bellman, hf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          omega
        · rintro ⟨c, n, hp, _, hn⟩
          cases hp with
          | stop h => simp [hf] at h
          | step _ _ _ => omega
  | succ fuel ih =>
      by_cases ht : P.terminal s = true
      · simp only [bellman, ht, Bool.true_eq, ↓reduceIte]
        constructor
        · intro _
          exact ⟨0, 0, Path.stop ht, Nat.zero_le _, Nat.zero_le _⟩
        · intro _
          exact Nat.zero_le _
      · have hf : P.terminal s = false := by cases h : P.terminal s <;> simp_all
        rw [bellman, if_neg (by simpa using hf), best_le_iff cap k hk]
        constructor
        · rintro ⟨v, hv, hvk⟩
          obtain ⟨⟨a, t⟩, hmove, rfl⟩ := List.mem_map.mp hv
          change a + bellman P cap fuel t ≤ k at hvk
          have ha : a ≤ k := by omega
          have hchild : bellman P cap fuel t ≤ k - a := by omega
          obtain ⟨c, n, hp, hck, hnf⟩ := (ih (k - a) (by omega) t).mp hchild
          refine ⟨a + c, n + 1, Path.step hf hmove hp, ?_, ?_⟩ <;> omega
        · rintro ⟨c, n, hp, hck, hnf⟩
          cases hp with
          | stop h => simp [hf] at h
          | @step _ t a c n _ hmove htail =>
              have hc : c < cap := by omega
              have hd := (ih c hc t).mpr ⟨c, n, htail, le_rfl, by omega⟩
              refine ⟨a + bellman P cap fuel t, ?_, ?_⟩
              · exact List.mem_map.mpr ⟨(a, t), hmove, rfl⟩
              · omega

/-- Discarding states cannot introduce a path. -/
theorem path_simulation {S : Type*} (P Q : FiniteProblem S)
    (ht : ∀ s, P.terminal s = true → Q.terminal s = true)
    (hn : ∀ s, P.terminal s = false → Q.terminal s = false)
    (hm : ∀ s e, e ∈ P.moves s → e ∈ Q.moves s)
    {s : S} {c n : ℕ} (h : Path P s c n) : Path Q s c n := by
  induction h with
  | stop h => exact Path.stop (ht _ h)
  | step hstop hmove htail ih => exact Path.step (hn _ hstop) (hm _ _ hmove) ih

def stateCount (n q B : ℕ) : ℕ := (n + 1) * (2 * B + 1) ^ (q - 1)

def transitionWork (n q B : ℕ) : ℕ :=
  stateCount n q B * (2 ^ q - 1) * (q * q)

theorem state_count_as_card (n q B : ℕ) :
    Fintype.card (Fin (n + 1) × (Fin (q - 1) → Fin (2 * B + 1))) =
      stateCount n q B := by simp [stateCount]

theorem work_bound_from_classes (n q B : ℕ) (hq : 1 ≤ q) (hb : q ≤ 2 * B + 1) :
    transitionWork n q B ≤
      (n + 1) * (2 * B + 1) ^ (2 * B) *
        2 ^ (2 * B + 1) * ((2 * B + 1) * (2 * B + 1)) := by
  have hpow : (2 * B + 1) ^ (q - 1) ≤ (2 * B + 1) ^ (2 * B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmask : 2 ^ q - 1 ≤ 2 ^ (2 * B + 1) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hb)
  have hsq : q * q ≤ (2 * B + 1) * (2 * B + 1) := Nat.mul_le_mul hb hb
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left (n + 1) hpow) hmask) hsq

end NormalizedSPChallenge

/- Source module: Columns -/

namespace NormalizedSPChallenge

def advances {A : Type*} : Option A → ℕ
  | none => 0
  | some _ => 1

def projectColumn {A : Type*} [DecidableEq A] {m : ℕ}
    (c : Fin m → Option A) (i j : Fin m) : DriftStep :=
  ⟨advances (c i), advances (c j), columnCost (List.ofFn c)⟩

theorem column_projection_legal {A : Type*} [DecidableEq A] {m : ℕ}
    (c : Fin m → Option A) (i j : Fin m) : LegalStep m (projectColumn c i j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : c i <;> simp [projectColumn, advances, h]
  · cases h : c j <;> simp [projectColumn, advances, h]
  · intro h
    have hneq : c i ≠ c j := by
      intro he
      exact h (by simp [projectColumn, he])
    have hi : c i ∈ List.ofFn c := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hj : c j ∈ List.ofFn c := List.mem_ofFn.mpr ⟨j, rfl⟩
    have hb := nonconstant_column_lower (List.ofFn c) ⟨c i, hi, c j, hj, hneq⟩
    simpa [projectColumn] using hb

/-- Literal columns, every prefix, every pair of rows; no stochastic assumptions. -/
theorem alignment_prefix_band {A : Type*} [DecidableEq A] {m : ℕ}
    (K : ℕ) (hm : 2 ≤ m) (pre post : List (Fin m → Option A))
    (hcost : ((pre ++ post).map fun c => columnCost (List.ofFn c)).sum ≤ K)
    (i j : Fin m) :
    (drift (pre.map fun c => projectColumn c i j)).natAbs ≤ K / (m - 1) := by
  apply prefix_band m K hm
    (pre.map fun c => projectColumn c i j)
    (post.map fun c => projectColumn c i j)
  · intro s hs
    rw [← List.map_append] at hs
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
    exact column_projection_legal c i j
  · simpa [traceCost, List.map_append, List.map_map, Function.comp_def, projectColumn] using hcost

theorem list_sum_finset_swap {R I : Type*} [Fintype I] (xs : List R)
    (f : R → I → ℕ) :
    (xs.map fun x => ∑ i, f x i).sum = ∑ i, (xs.map fun x => f x i).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Finset.sum_add_distrib]

/-- The row-pair and column definitions are exactly the same SP-Hamming objective. -/
theorem row_column_identity {A : Type*} [DecidableEq A] {n : ℕ}
    (rows : List (Fin n → A)) :
    pairCost hamming rows = ∑ j, columnCost (rows.map fun r => r j) := by
  induction rows with
  | nil => simp [pairCost, columnCost]
  | cons r rows ih =>
      simp only [pairCost, List.map_cons, columnCost]
      have hswap := list_sum_finset_swap rows (fun x j => discrete (r j) (x j))
      change (rows.map (hamming r)).sum = _ at hswap
      rw [hswap, ih, ← Finset.sum_add_distrib]
      simp only [List.map_map, Function.comp_def, columnCost]

theorem weighted_cross_expansion {R : Type*} (d : R → R → ℕ)
    (w : ℕ) (x : R) (ys : List (ℕ × R)) :
    crossCost d (List.replicate w x) (expand ys) =
      w * (ys.map fun z => z.1 * d x z.2).sum := by
  rw [cross_replicate]
  congr 1
  induction ys with
  | nil => simp [expand]
  | cons y ys ih =>
      rcases y with ⟨v, y⟩
      simp [expand, List.map_append, List.sum_append, ih]

theorem weighted_expansion {R : Type*} (d : R → R → ℕ)
    (hz : ∀ x, d x x = 0) (ys : List (ℕ × R)) :
    pairCost d (expand ys) = weightedCost d ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      rcases y with ⟨w, x⟩
      simp only [expand, pair_append, pair_replicate d hz,
        weighted_cross_expansion, ih, weightedCost]
      omega

theorem sum_map_mono {R : Type*} (f g : R → ℕ) (xs : List R)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem distinct_weighted_lower {R : Type*} (d : R → R → ℕ)
    (ys : List (ℕ × R))
    (hd : ys.Pairwise (fun a b => 1 ≤ d a.2 b.2)) :
    interMass (ys.map Prod.fst) ≤ weightedCost d ys := by
  induction ys with
  | nil => simp [interMass, weightedCost]
  | cons x ys ih =>
      rcases x with ⟨w, x⟩
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
      have hs := sum_map_mono Prod.fst (fun z : ℕ × R => z.1 * d x z.2) ys
        (fun y hy => by have hh := hx y hy; nlinarith)
      have htail := ih ht
      simp only [List.map_cons, interMass, weightedCost]
      nlinarith

/-- All ingredients of the effective-class bound for a synchronized alignment. -/
theorem synchronized_class_bound {R : Type*} (d : R → R → ℕ)
    (ys : List (ℕ × R)) (K : ℕ)
    (hw : ∀ z ∈ ys, 1 ≤ z.1) (hq : 2 ≤ ys.length)
    (hd : ys.Pairwise (fun a b => 1 ≤ d a.2 b.2))
    (hcost : weightedCost d ys ≤ K) :
    ys.length ≤ 2 * (K / ((ys.map Prod.fst).sum - 1)) + 1 := by
  have hw' : ∀ w ∈ ys.map Prod.fst, 1 ≤ w := by
    intro w h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact hw z hz
  have hm := positive_mass (ys.map Prod.fst) hw'
  rw [List.length_map] at hm
  have hl := interclass_linear_lower (ys.map Prod.fst) hw' (by simpa using hq)
  have hd' := distinct_weighted_lower d ys hd
  apply class_bound ys.length (ys.map Prod.fst).sum K (hq.trans hm)
  simp only [List.length_map] at hl
  omega

/-- Distinct decoded words force a positive Hamming distance on their padded rows. -/
theorem distinct_decoding_hamming {A W : Type*} [DecidableEq A] {n : ℕ}
    (decode : (Fin n → A) → W) (a b : Fin n → A)
    (h : decode a ≠ decode b) : 1 ≤ hamming a b := by
  by_contra hb
  have hz : hamming a b = 0 := by omega
  have he := (hamming_eq_zero_iff a b).mp hz
  exact h (congrArg decode he)

end NormalizedSPChallenge

/- Source module: Compression -/

namespace NormalizedSPChallenge

def decodeRow {A : Type*} {n : ℕ} (r : Fin n → Option A) : List A :=
  (List.ofFn r).filterMap id

def Chosen {R : Type*} (groups : List (List R)) (ys : List (ℕ × R)) : Prop :=
  List.Forall₂ (fun g z => z.1 = g.length ∧ z.2 ∈ g) groups ys

theorem synchronized_has_weights {R : Type*} {groups : List (List R)} {out : List R}
    (h : Synchronized groups out) :
    ∃ ys : List (ℕ × R), Chosen groups ys ∧ expand ys = out := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons g gs x out hx htail ih =>
      obtain ⟨ys, hc, he⟩ := ih
      exact ⟨(g.length, x) :: ys, List.Forall₂.cons ⟨rfl, hx⟩ hc,
        by simp [expand, he]⟩

theorem chosen_weights {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) : ys.map Prod.fst = groups.map List.length := by
  induction h with
  | nil => rfl
  | cons h htail ih => simp [h.1, ih]

theorem chosen_mem {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) {z : ℕ × R} (hz : z ∈ ys) :
    ∃ g ∈ groups, z.1 = g.length ∧ z.2 ∈ g := by
  induction h with
  | nil => simp at hz
  | @cons g z' gs zs h htail ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨g, by simp, h⟩
      · obtain ⟨a, ha, hc⟩ := ih hz
        exact ⟨a, by simp [ha], hc⟩

theorem chosen_positive {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) (hne : ∀ g ∈ groups, g ≠ []) :
    ∀ z ∈ ys, 1 ≤ z.1 := by
  intro z hz
  obtain ⟨g, hg, he, _⟩ := chosen_mem h hz
  have hp : 0 < g.length := List.length_pos_iff.mpr (hne g hg)
  omega

theorem chosen_length {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) : ys.length = groups.length := by
  have hh := congrArg List.length (chosen_weights h)
  simpa using hh

theorem chosen_distinct {A : Type*} [DecidableEq A] {n : ℕ}
    {groups : List (List (Fin n → Option A))} {ys : List (ℕ × (Fin n → Option A))}
    (h : Chosen groups ys)
    (hd : groups.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, decodeRow x ≠ decodeRow y)) :
    ys.Pairwise (fun a b => 1 ≤ hamming a.2 b.2) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons g z gs zs hz htail ih =>
      obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp hd
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hgs⟩
      intro y hy
      obtain ⟨a, ha, _, hya⟩ := chosen_mem htail hy
      exact distinct_decoding_hamming decodeRow z.2 y.2 (hg a ha z.2 hz.2 y.2 hya)

/-- Actual padded rows, actual erasure of gaps, and actual positive multiplicities. -/
theorem compress_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A)))
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y) :
    ∃ ys : List (ℕ × (Fin n → Option A)),
      Chosen groups ys ∧
      (expand ys).map decodeRow = groups.flatten.map decodeRow ∧
      weightedCost hamming ys ≤ pairCost hamming groups.flatten := by
  obtain ⟨out, hout, hcost⟩ := synchronize_all hamming hamming_symmetric hamming_zero
    groups hne []
  obtain ⟨ys, hchosen, he⟩ := synchronized_has_weights hout
  refine ⟨ys, hchosen, ?_, ?_⟩
  · rw [he]
    exact synchronized_preserves_input decodeRow hout hsame
  · rw [← weighted_expansion hamming hamming_zero, he]
    simpa using hcost

/-- Compression plus the sharp interclass inequality yields the input-size reduction. -/
theorem compressed_alignment_class_bound {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A))) (K : ℕ)
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y)
    (hdiff : groups.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, decodeRow x ≠ decodeRow y))
    (hq : 2 ≤ groups.length) (hcost : pairCost hamming groups.flatten ≤ K) :
    groups.length ≤ 2 * (K / ((groups.map List.length).sum - 1)) + 1 := by
  obtain ⟨ys, hc, _, hsc⟩ := compress_alignment groups hne hsame
  have hh := synchronized_class_bound hamming ys K (chosen_positive hc hne)
    (by simpa [chosen_length hc] using hq) (chosen_distinct hc hdiff) (hsc.trans hcost)
  simpa [chosen_length hc, chosen_weights hc] using hh

theorem pairCost_perm {R : Type*} (d : R → R → ℕ)
    (hs : ∀ x y, d x y = d y x) {xs ys : List R} (h : xs.Perm ys) :
    pairCost d xs = pairCost d ys := by
  induction h with
  | nil => rfl
  | @cons x xs ys hp ih =>
      have hsum := (hp.map (d x)).sum_eq
      simp only [pairCost, hsum, ih]
  | swap x y xs =>
      simp only [pairCost, List.map_cons, List.sum_cons]
      rw [hs x y]
      omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end NormalizedSPChallenge

/- Source module: Lattice -/

namespace NormalizedSPChallenge

def nextState {q : ℕ} (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → ℕ :=
  fun i => p i + if mask i then 1 else 0

def inBand {q : ℕ} (B : ℕ) (p : Fin q → ℕ) : Prop :=
  ∀ i j, Int.natAbs ((p i : ℤ) - p j) ≤ B

def legalMask {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Prop :=
  (∃ i, mask i = true) ∧ ∀ i, mask i = true → p i < (words i).length

def maskColumn {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → Option A :=
  fun i => if mask i then (words i)[p i]? else none

def maskCost {A : Type*} [DecidableEq A] {q : ℕ} (weights : Fin q → ℕ)
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, maskColumn words p mask i))

noncomputable def latticeProblem {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) : FiniteProblem (Fin q → ℕ) := by
  classical
  exact {
    terminal := fun p => decide (∀ i, p i = (words i).length)
    moves := fun p =>
      ((Finset.univ : Finset (Fin q → Bool)).toList.filter
        (fun mask => decide (legalMask words p mask ∧ allowed (nextState p mask)))).map
        (fun mask => (maskCost weights words p mask, nextState p mask))
  }

theorem lattice_move_iff {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (p t : Fin q → ℕ) (c : ℕ) :
    (c, t) ∈ (latticeProblem weights words allowed).moves p ↔
      ∃ mask, legalMask words p mask ∧ allowed (nextState p mask) ∧
        maskCost weights words p mask = c ∧ nextState p mask = t := by
  classical
  simp [latticeProblem, List.mem_map, List.mem_filter, Prod.mk.injEq,
    and_assoc, and_left_comm, and_comm]

theorem lattice_terminal_iff {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ) :
    (latticeProblem weights words allowed).terminal p = true ↔
      ∀ i, p i = (words i).length := by
  classical
  simp [latticeProblem]

theorem mask_rank_increases {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) (h : legalMask words p mask) :
    (∑ i, p i) + 1 ≤ ∑ i, nextState p mask i := by
  obtain ⟨⟨j, hj⟩, _⟩ := h
  have hlt : (∑ i, p i) < ∑ i, nextState p mask i := by
    apply Finset.sum_lt_sum
    · intro i hi
      simp only [nextState]
      omega
    · exact ⟨j, by simp, by simp [nextState, hj]⟩
  omega

theorem path_fuel_bound {S : Type*} (P : FiniteProblem S) (rank : S → ℕ) (N : ℕ)
    (hterminal : ∀ s, P.terminal s = true → rank s ≤ N)
    (hstep : ∀ s c t, (c, t) ∈ P.moves s → rank s + 1 ≤ rank t)
    {s : S} {c n : ℕ} (hp : Path P s c n) : rank s + n ≤ N := by
  induction hp with
  | stop h => simpa using hterminal _ h
  | step _ hm _ ih =>
      have hinc := hstep _ _ _ hm
      omega

/-- Fuel equal to the total input length covers every possible complete alignment. -/
theorem lattice_path_fuel {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {c n : ℕ}
    (hp : Path (latticeProblem weights words allowed) p c n) :
    (∑ i, p i) + n ≤ ∑ i, (words i).length := by
  apply path_fuel_bound (latticeProblem weights words allowed)
    (fun p => ∑ i, p i) (∑ i, (words i).length) ?_ ?_ hp
  · intro s hs
    have he := (lattice_terminal_iff weights words allowed s).mp hs
    exact Finset.sum_le_sum (fun i hi => le_of_eq (he i))
  · intro s c t hm
    obtain ⟨mask, hl, _, _, rfl⟩ := (lattice_move_iff weights words allowed s t c).mp hm
    exact mask_rank_increases words s mask hl

/-- Concrete exact decision theorem for the compressed, banded prefix lattice. -/
theorem banded_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K : ℕ) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ c n, Path (latticeProblem weights words (inBand B)) (fun _ => 0) c n ∧ c ≤ K := by
  rw [bellman_correct _ _ _ K (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    exact ⟨c, n, hp, hc⟩
  · rintro ⟨c, n, hp, hc⟩
    have hf := lattice_path_fuel weights words (inBand B) hp
    exact ⟨c, n, hp, hc, by simpa using hf⟩

end NormalizedSPChallenge

/- Source module: StateCount -/

namespace NormalizedSPChallenge

/-- The actual finite prefix states of the input that satisfy the searched band. -/
noncomputable def inputBandStates {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Finset ((i : Fin (q + 1)) → Fin (lengths i + 1)) := by
  classical
  exact Finset.univ.filter (fun p => inBand B (fun i => (p i).val))

/-- Record the reference coordinate and each other coordinate's shifted offset.
    This is an explicit injection, not an assumed rectangular-state model. -/
noncomputable def inputBandCode {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ)
    (p : inputBandStates lengths B) :
    Fin (lengths 0 + 1) × (Fin q → Fin (2 * B + 1)) := by
  classical
  have hb : inBand B (fun i => (p.val i).val) :=
    (Finset.mem_filter.mp p.property).2
  refine ⟨p.val 0, fun i => ⟨(p.val i.succ).val + B - (p.val 0).val, ?_⟩⟩
  have hu : ((p.val i.succ).val : ℤ) - (p.val 0).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hb i.succ 0)
  omega

theorem inputBandCode_injective {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Function.Injective (inputBandCode lengths B) := by
  classical
  intro p r he
  have href : (p.val 0).val = (r.val 0).val := by
    exact congrArg (fun z => z.1.val) he
  have hp : inBand B (fun i => (p.val i).val) :=
    (Finset.mem_filter.mp p.property).2
  have hr : inBand B (fun i => (r.val i).val) :=
    (Finset.mem_filter.mp r.property).2
  apply Subtype.ext
  funext i
  apply Fin.ext
  refine Fin.cases href (fun j => ?_) i
  have hoff : (p.val j.succ).val + B - (p.val 0).val =
      (r.val j.succ).val + B - (r.val 0).val :=
    congrArg (fun z => (z.2 j).val) he
  have hpLow : ((p.val 0).val : ℤ) - (p.val j.succ).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hp 0 j.succ)
  have hrLow : ((r.val 0).val : ℤ) - (r.val j.succ).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hr 0 j.succ)
  omega

/-- The concrete banded input lattice has at most the advertised number of states. -/
theorem input_band_state_count {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    (inputBandStates lengths B).card ≤ stateCount (lengths 0) (q + 1) B := by
  classical
  have h := Fintype.card_le_of_injective (inputBandCode lengths B)
    (inputBandCode_injective lengths B)
  simpa [stateCount] using h

end NormalizedSPChallenge

/- Source module: Conversion -/

namespace NormalizedSPChallenge

/-- Ordinary padded alignment columns; erasing `none` in each row spells the input. -/
def spellColumns {A : Type*} {q : ℕ} : List (Fin q → Option A) → Fin q → List A
  | [], _ => []
  | c :: cs, i => (c i).toList ++ spellColumns cs i

def columnWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, c i))

def columnsWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) : List (Fin q → Option A) → ℕ
  | [] => 0
  | c :: cs => columnWeight weights c + columnsWeight weights cs

def columnMask {A : Type*} {q : ℕ} (c : Fin q → Option A) : Fin q → Bool :=
  fun i => (c i).isSome

def prefixState {A : Type*} {q : ℕ} (p : Fin q → ℕ)
    (cs : List (Fin q → Option A)) : Fin q → ℕ :=
  fun i => p i + (spellColumns cs i).length

def NonemptyColumns {A : Type*} {q : ℕ} (cs : List (Fin q → Option A)) : Prop :=
  ∀ c ∈ cs, ∃ i, c i ≠ none

def IsColumnAlignment {A : Type*} {q : ℕ}
    (words : Fin q → List A) (cs : List (Fin q → Option A)) : Prop :=
  NonemptyColumns cs ∧ ∀ i, spellColumns cs i = words i

def SourceSuffix {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ i, p i ≤ (words i).length ∧ (words i).drop (p i) = spellColumns cs i

def AllowedPrefixes {A : Type*} {q : ℕ} (allowed : (Fin q → ℕ) → Prop)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ pre post, cs = pre ++ post → allowed (prefixState p pre)

theorem spellColumns_append {A : Type*} {q : ℕ}
    (xs ys : List (Fin q → Option A)) (i : Fin q) :
    spellColumns (xs ++ ys) i = spellColumns xs i ++ spellColumns ys i := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp [spellColumns, ih, List.append_assoc]

theorem columnsWeight_append {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (xs ys : List (Fin q → Option A)) :
    columnsWeight weights (xs ++ ys) = columnsWeight weights xs + columnsWeight weights ys := by
  induction xs with
  | nil => simp [columnsWeight]
  | cons c xs ih => simp [columnsWeight, ih, Nat.add_assoc]

theorem prefixState_cons {A : Type*} {q : ℕ} (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A)) :
    prefixState p (c :: cs) = prefixState (nextState p (columnMask c)) cs := by
  funext i
  cases h : c i <;> simp [prefixState, spellColumns, nextState, columnMask, h,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem prefixState_nil {A : Type*} {q : ℕ} (p : Fin q → ℕ) :
    prefixState p ([] : List (Fin q → Option A)) = p := by
  funext i
  rfl

theorem drop_head_getElem {A : Type*} (xs : List A) (n : ℕ) :
    (xs.drop n).head? = xs[n]? := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
      cases n with
      | zero => rfl
      | succ n => simpa using ih n

theorem drop_succ_tail {A : Type*} (xs : List A) (n : ℕ) :
    xs.drop (n + 1) = (xs.drop n).tail := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
      cases n with
      | zero => rfl
      | succ n => simpa using ih n

theorem getElem_some_of_lt {A : Type*} (xs : List A) (n : ℕ)
    (h : n < xs.length) : ∃ a, xs[n]? = some a := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
      cases n with
      | zero => exact ⟨a, rfl⟩
      | succ n =>
          obtain ⟨b, hb⟩ := ih n (by simpa using h)
          exact ⟨b, by simpa using hb⟩

theorem drop_cons_of_getElem {A : Type*} (xs : List A) (n : ℕ) (a : A)
    (h : xs[n]? = some a) : xs.drop n = a :: xs.drop (n + 1) := by
  have hh : (xs.drop n).head? = some a := by rw [drop_head_getElem, h]
  have ht := drop_succ_tail xs n
  cases hd : xs.drop n with
  | nil => simp [hd] at hh
  | cons b bs =>
      have hba : b = a := by simpa [hd] using hh
      subst b
      have hn : xs.drop (n + 1) = bs := by simpa [hd] using ht
      simp [hd, hn]

theorem legal_column_mask {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) (hc : ∃ i, c i ≠ none) :
    legalMask words p (columnMask c) := by
  constructor
  · obtain ⟨i, hi⟩ := hc
    refine ⟨i, ?_⟩
    cases he : c i <;> simp [columnMask, he] at *
  · intro i hi
    have hl := congrArg List.length (hs i).2
    cases he : c i with
    | none => simp [columnMask, he] at hi
    | some a =>
        simp only [spellColumns, he, Option.toList_some, List.cons_append,
          List.nil_append, List.length_cons, List.length_drop] at hl
        omega

theorem mask_column_eq {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) :
    maskColumn words p (columnMask c) = c := by
  funext i
  cases he : c i with
  | none => simp [maskColumn, columnMask, he]
  | some a =>
      have hh : (words i)[p i]? = some a := by
        rw [← drop_head_getElem, (hs i).2]
        simp [spellColumns, he]
      simp [maskColumn, columnMask, he, hh]

theorem suffix_after_column {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) :
    SourceSuffix words (nextState p (columnMask c)) cs := by
  intro i
  have hi := hs i
  cases he : c i with
  | none => simpa [nextState, columnMask, spellColumns, he] using hi
  | some a =>
      have hl := congrArg List.length hi.2
      have hb : p i + 1 ≤ (words i).length := by
        simp [spellColumns, he, List.length_drop] at hl
        omega
      refine ⟨by simpa [nextState, columnMask, he] using hb, ?_⟩
      simp only [nextState, columnMask, he, Option.isSome_some, ↓reduceIte]
      rw [drop_succ_tail, hi.2]
      simp [spellColumns, he]

theorem allowed_prefixes_tail {A : Type*} {q : ℕ}
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (h : AllowedPrefixes allowed p (c :: cs)) :
    AllowedPrefixes allowed (nextState p (columnMask c)) cs := by
  intro pre post he
  have hh := h (c :: pre) post (by simp [he])
  simpa only [prefixState_cons] using hh

theorem allowed_prefixes_cons {A : Type*} {q : ℕ}
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hp : allowed p)
    (ht : AllowedPrefixes allowed (nextState p (columnMask c)) cs) :
    AllowedPrefixes allowed p (c :: cs) := by
  intro pre post he
  cases pre with
  | nil => simpa [prefixState_nil] using hp
  | cons d pre =>
      obtain ⟨hcd, hrest⟩ : c = d ∧ cs = pre ++ post := List.cons.inj he
      subst d
      rw [prefixState_cons]
      exact ht pre post hrest

/-- Every literal padded alignment determines a path of exactly its column cost. -/
theorem columns_to_path {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (cs : List (Fin q → Option A))
    (p : Fin q → ℕ) (hs : SourceSuffix words p cs)
    (hn : NonemptyColumns cs) (ha : AllowedPrefixes allowed p cs) :
    Path (latticeProblem weights words allowed) p (columnsWeight weights cs) cs.length := by
  induction cs generalizing p with
  | nil =>
      apply Path.stop
      apply (lattice_terminal_iff weights words allowed p).mpr
      intro i
      have hb := (hs i).1
      have hl := congrArg List.length (hs i).2
      simp [spellColumns, List.length_drop] at hl
      omega
  | cons c cs ih =>
      have hl := legal_column_mask words p c cs hs (hn c (by simp))
      have he := mask_column_eq words p c cs hs
      have hnext := suffix_after_column words p c cs hs
      have hat := allowed_prefixes_tail allowed p c cs ha
      have hallow : allowed (nextState p (columnMask c)) := by
        have hh := hat [] cs rfl
        simpa [prefixState_nil] using hh
      have htail := ih (nextState p (columnMask c)) hnext
        (fun d hd => hn d (by simp [hd])) hat
      have hnot : (latticeProblem weights words allowed).terminal p = false := by
        cases ht : (latticeProblem weights words allowed).terminal p with
        | false => rfl
        | true =>
            have ht' := (lattice_terminal_iff weights words allowed p).mp ht
            obtain ⟨i, hi⟩ := hl.1
            have hlt := hl.2 i hi
            have := ht' i
            omega
      have hcost : maskCost weights words p (columnMask c) = columnWeight weights c := by
        simp only [maskCost, columnWeight, he]
      have hmove : (columnWeight weights c, nextState p (columnMask c)) ∈
          (latticeProblem weights words allowed).moves p := by
        apply (lattice_move_iff weights words allowed p _ _).mpr
        exact ⟨columnMask c, hl, hallow, hcost, rfl⟩
      simpa only [columnsWeight, List.length_cons] using Path.step hnot hmove htail

theorem legal_mask_roundtrip {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool)
    (h : legalMask words p mask) : columnMask (maskColumn words p mask) = mask := by
  funext i
  cases hm : mask i with
  | false => simp [columnMask, maskColumn, hm]
  | true =>
      obtain ⟨a, ha⟩ := getElem_some_of_lt (words i) (p i) (h.2 i hm)
      simp [columnMask, maskColumn, hm, ha]

theorem suffix_before_mask {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool)
    (cs : List (Fin q → Option A)) (hl : legalMask words p mask)
    (hs : SourceSuffix words (nextState p mask) cs) :
    SourceSuffix words p (maskColumn words p mask :: cs) := by
  intro i
  have hi := hs i
  cases hm : mask i with
  | false => simpa [spellColumns, nextState, maskColumn, hm] using hi
  | true =>
      have hlt := hl.2 i hm
      obtain ⟨a, ha⟩ := getElem_some_of_lt (words i) (p i) hlt
      refine ⟨by omega, ?_⟩
      have ht : (words i).drop (p i + 1) = spellColumns cs i := by
        simpa [nextState, hm] using hi.2
      rw [drop_cons_of_getElem (words i) (p i) a ha, ht]
      simp [spellColumns, maskColumn, hm, ha]

/-- Conversely every lattice path expands to ordinary padded input rows. -/
theorem path_to_columns {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {cost len : ℕ}
    (hp : Path (latticeProblem weights words allowed) p cost len)
    (ha : allowed p) :
    ∃ cs : List (Fin q → Option A),
      SourceSuffix words p cs ∧ NonemptyColumns cs ∧
      AllowedPrefixes allowed p cs ∧ columnsWeight weights cs = cost ∧ cs.length = len := by
  revert ha
  induction hp with
  | @stop s ht =>
      intro ha
      have hs := (lattice_terminal_iff weights words allowed s).mp ht
      refine ⟨[], ?_, ?_, ?_, rfl, rfl⟩
      · intro i
        simp [hs i, spellColumns]
      · simp [NonemptyColumns]
      · intro pre post he
        have hh : pre = [] := (List.append_eq_nil_iff.mp he.symm).1
        subst pre
        simpa [prefixState_nil] using ha
  | @step s t a c n hstop hm htail ih =>
      intro ha
      obtain ⟨mask, hl, hn, hcost, heq⟩ :=
        (lattice_move_iff weights words allowed s t a).mp hm
      subst t
      obtain ⟨cs, hs, hne, hal, hc, hlen⟩ := ih hn
      let col := maskColumn words s mask
      have hround : columnMask col = mask := legal_mask_roundtrip words s mask hl
      have hcolne : ∃ i, col i ≠ none := by
        obtain ⟨i, hi⟩ := hl.1
        obtain ⟨x, hx⟩ := getElem_some_of_lt (words i) (s i) (hl.2 i hi)
        exact ⟨i, by simp [col, maskColumn, hi, hx]⟩
      refine ⟨col :: cs, suffix_before_mask words s mask cs hl hs, ?_, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hcolne
        · exact hne d hd
      · apply allowed_prefixes_cons allowed s col cs ha
        simpa only [hround] using hal
      · simp only [columnsWeight, hc]
        have hcolcost : columnWeight weights col = a := by
          simpa only [columnWeight, maskCost, col] using hcost
        rw [hcolcost]
      · simp [hlen]

/-- Exact decision equivalence for actual column alignments in the band.
    Both conversions are proved above; no representation equivalence is a hypothesis. -/
theorem banded_alignment_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K : ℕ) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ K := by
  rw [banded_decision]
  constructor
  · rintro ⟨c, n, hp, hc⟩
    obtain ⟨cs, hs, hn, ha, hcost, _⟩ := path_to_columns weights words (inBand B) hp
      (by simp [inBand])
    refine ⟨cs, ⟨hn, ?_⟩, ha, ?_⟩
    · intro i
      simpa using (hs i).2.symm
    · simpa only [hcost] using hc
  · rintro ⟨cs, ⟨hn, hw⟩, ha, hc⟩
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (hw i).symm⟩
    exact ⟨columnsWeight weights cs, cs.length,
      columns_to_path weights words (inBand B) cs (fun _ => 0) hs hn ha, hc⟩

end NormalizedSPChallenge

/- Source module: WeightedBand -/

namespace NormalizedSPChallenge

def totalWeight {q : ℕ} (weights : Fin q → ℕ) : ℕ := (List.ofFn weights).sum

theorem expand_length {R : Type*} (ys : List (ℕ × R)) :
    (expand ys).length = (ys.map Prod.fst).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rcases y with ⟨w, x⟩; simp [expand, ih]

theorem mem_expand {R : Type*} {ys : List (ℕ × R)} {w : ℕ} {x : R}
    (h : (w, x) ∈ ys) (hw : 0 < w) : x ∈ expand ys := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp [expand, hw.ne']
      · have ht := ih h
        simp [expand, ht]

theorem columnWeight_expansion {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) :
    columnWeight weights c = columnCost
      (expand (List.ofFn fun i => (weights i, c i))) := by
  exact (weighted_expansion discrete (fun x => by simp [discrete]) _).symm

theorem weighted_column_lower {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (c : Fin q → Option A) (i j : Fin q) (hneq : c i ≠ c j) :
    totalWeight weights - 1 ≤ columnWeight weights c := by
  let ys := List.ofFn fun i => (weights i, c i)
  have hi : c i ∈ expand ys := mem_expand (List.mem_ofFn.mpr ⟨i, rfl⟩) (hw i)
  have hj : c j ∈ expand ys := mem_expand (List.mem_ofFn.mpr ⟨j, rfl⟩) (hw j)
  have hb := nonconstant_column_lower (expand ys) ⟨c i, hi, c j, hj, hneq⟩
  rw [expand_length] at hb
  simpa [ys, totalWeight, columnWeight_expansion, List.map_ofFn, Function.comp_def] using hb

def weightedProject {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) (i j : Fin q) : DriftStep :=
  ⟨advances (c i), advances (c j), columnWeight weights c⟩

theorem weighted_project_legal {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (c : Fin q → Option A) (i j : Fin q) :
    LegalStep (totalWeight weights) (weightedProject weights c i j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : c i <;> simp [weightedProject, advances, h]
  · cases h : c j <;> simp [weightedProject, advances, h]
  · intro h
    apply weighted_column_lower weights hw c i j
    intro he
    exact h (by simp [weightedProject, he])

theorem weighted_trace_cost {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) (i j : Fin q) :
    traceCost (cs.map fun c => weightedProject weights c i j) = columnsWeight weights cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simpa only [traceCost, List.map_cons, List.sum_cons, weightedProject, columnsWeight]
        using congrArg (fun v => columnWeight weights c + v) ih

theorem weighted_trace_drift {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) (i j : Fin q) :
    drift (cs.map fun c => weightedProject weights c i j) =
      ((spellColumns cs i).length : ℤ) - (spellColumns cs j).length := by
  induction cs with
  | nil => simp [drift, spellColumns]
  | cons c cs ih =>
      simp only [List.map_cons, drift, List.sum_cons, weightedProject, spellColumns,
        List.length_append, Nat.cast_add] at *
      cases hi : c i <;> cases hj : c j <;>
        simp [hi, hj, advances] at * <;> omega

/-- Every actual weighted alignment of cost K lies in the normalized band. -/
theorem weighted_alignment_band {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i) (K : ℕ)
    (hm : 2 ≤ totalWeight weights) (cs : List (Fin q → Option A))
    (hcost : columnsWeight weights cs ≤ K) :
    AllowedPrefixes (inBand (K / (totalWeight weights - 1))) (fun _ => 0) cs := by
  intro pre post he i j
  have hb := prefix_band (totalWeight weights) K hm
    (pre.map fun c => weightedProject weights c i j)
    (post.map fun c => weightedProject weights c i j)
    (by
      intro s hs
      rw [← List.map_append] at hs
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
      exact weighted_project_legal weights hw c i j)
    (by
      rw [← List.map_append, weighted_trace_cost, ← he]
      exact hcost)
  simpa [weighted_trace_drift, prefixState] using hb

end NormalizedSPChallenge

/- Source module: RowConversion -/

namespace NormalizedSPChallenge

/-- Transpose actual padded rows into an ordered list of ordinary columns. -/
def rowsToColumns {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) : List (Fin q → Option A) :=
  List.ofFn (fun j => fun i => rows i j)

theorem row_spell_filterMap {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) (i : Fin q) :
    spellColumns cs i = (cs.map (fun c => c i)).filterMap id := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : c i <;> simp [spellColumns, h, ih]

/-- Transposition preserves literal erasure of every padded input row. -/
theorem rows_to_columns_spell {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) (i : Fin q) :
    spellColumns (rowsToColumns rows) i = decodeRow (rows i) := by
  rw [row_spell_filterMap]
  simp [rowsToColumns, decodeRow, List.map_ofFn, Function.comp_def]

/-- The cross term in weighted row Hamming distance commutes with coordinate summation. -/
theorem weighted_row_cross_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (r : Fin n → A) (ys : List (ℕ × (Fin n → A))) :
    (ys.map fun z => z.1 * hamming r z.2).sum =
      ∑ j, (ys.map fun z => z.1 * discrete (r j) (z.2 j)).sum := by
  simpa only [hamming, Finset.mul_sum] using
    (list_sum_finset_swap ys (fun z j => z.1 * discrete (r j) (z.2 j)))

/-- Exact weighted Fubini identity, including arbitrary multiplicities and zero weights. -/
theorem weighted_row_column_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (ys : List (ℕ × (Fin n → A))) :
    weightedCost hamming ys =
      ∑ j, weightedCost discrete (ys.map fun z => (z.1, z.2 j)) := by
  induction ys with
  | nil => simp [weightedCost]
  | cons z ys ih =>
    rcases z with ⟨w, r⟩
    simp only [weightedCost, List.map_cons, Prod.fst, Prod.snd, List.map_map]
    rw [weighted_row_cross_sum, ih]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Function.comp_def]

/-- Recursive column scoring equals its list-sum form. -/
theorem row_columns_weight_sum {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) :
    columnsWeight weights cs = (cs.map (columnWeight weights)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [columnsWeight, ih]

/-- Concrete transposition preserves the complete weighted SP objective. -/
theorem rows_to_columns_cost {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    columnsWeight weights (rowsToColumns rows) =
      weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
  calc
    columnsWeight weights (rowsToColumns rows) =
        ∑ j, columnWeight weights (fun i => rows i j) := by
          simp [row_columns_weight_sum, rowsToColumns, List.map_ofFn, List.sum_ofFn]
    _ = weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
      simpa [columnWeight, List.map_ofFn, Function.comp_def] using
        (weighted_row_column_sum (List.ofFn fun i => (weights i, rows i))).symm

/-- Remove exactly all-gap columns, without reordering any surviving column. -/
noncomputable def removeGapColumns {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) : List (Fin q → Option A) := by
  classical
  exact cs.filter (fun c => decide (∃ i, c i ≠ none))

theorem remove_gap_columns_nonempty {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) : NonemptyColumns (removeGapColumns cs) := by
  classical
  intro c hc
  have h := (List.mem_filter.mp hc).2
  exact of_decide_eq_true h

/-- Removing all-gap columns leaves the ordered ungapped words unchanged. -/
theorem remove_gap_columns_spell {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) (i : Fin q) :
    spellColumns (removeGapColumns cs) i = spellColumns cs i := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : ∃ k, c k ≠ none
    · simpa [removeGapColumns, hc, spellColumns] using
        congrArg (fun xs : List A => (c i).toList ++ xs) ih
    · have hi : c i = none := by
        by_contra h
        exact hc ⟨i,h⟩
      simpa [removeGapColumns, hc, spellColumns, hi] using ih

/-- A weighted class list whose symbols all coincide has zero column score. -/
theorem row_constant_weight_zero {A : Type*} [DecidableEq A]
    (ws : List ℕ) (a : A) : weightedCost discrete (ws.map fun w => (w,a)) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [weightedCost, discrete, List.map_map, Function.comp_def, ih]

theorem all_gap_column_zero {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) (hc : ∀ i, c i = none) :
    columnWeight weights c = 0 := by
  have he : c = fun _ => none := funext hc
  subst c
  simpa only [columnWeight, List.map_ofFn, Function.comp_def] using
    row_constant_weight_zero (List.ofFn weights) (none : Option A)

/-- All-gap deletion preserves the exact weighted SP score. -/
theorem remove_gap_columns_weight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) :
    columnsWeight weights (removeGapColumns cs) = columnsWeight weights cs := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : ∃ i, c i ≠ none
    · simpa [removeGapColumns, hc, columnsWeight] using
        congrArg (fun x : ℕ => columnWeight weights c + x) ih
    · have hzero : columnWeight weights c = 0 := by
        apply all_gap_column_zero
        intro i
        by_contra hi
        exact hc ⟨i,hi⟩
      simpa [removeGapColumns, hc, columnsWeight, hzero] using ih

/-- Every finite padded-row matrix becomes a legal ordinary column alignment. -/
theorem clean_rows_is_alignment {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) :
    IsColumnAlignment (fun i => decodeRow (rows i))
      (removeGapColumns (rowsToColumns rows)) := by
  refine ⟨remove_gap_columns_nonempty _, ?_⟩
  intro i
  rw [remove_gap_columns_spell, rows_to_columns_spell]

theorem clean_rows_cost {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    columnsWeight weights (removeGapColumns (rowsToColumns rows)) =
      weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
  rw [remove_gap_columns_weight, rows_to_columns_cost]

/-- The weighted representatives output by compression have an actual column realization. -/
theorem chosen_rows_column_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (ys : List (ℕ × (Fin n → Option A))) :
    ∃ cs : List (Fin ys.length → Option A),
      IsColumnAlignment (fun i => decodeRow (ys.get i).2) cs ∧
      columnsWeight (fun i => (ys.get i).1) cs = weightedCost hamming ys := by
  let rows : Fin ys.length → Fin n → Option A := fun i => (ys.get i).2
  refine ⟨removeGapColumns (rowsToColumns rows), clean_rows_is_alignment rows, ?_⟩
  rw [clean_rows_cost]
  have he : List.ofFn (fun i : Fin ys.length => ((ys.get i).1, rows i)) = ys := by
    change List.ofFn (fun i => ys.get i) = ys
    exact List.ofFn_get ys
  rw [he]

end NormalizedSPChallenge

/- Source module: EndToEnd -/

namespace NormalizedSPChallenge

/-- The band restriction is eliminated from the conclusion: this is ordinary
    unrestricted weighted SP-Hamming alignment on the supplied input words. -/
theorem normalized_weighted_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A),
        IsColumnAlignment words cs ∧ columnsWeight weights cs ≤ K := by
  rw [banded_alignment_decision]
  constructor
  · rintro ⟨cs, ha, _, hc⟩
    exact ⟨cs, ha, hc⟩
  · rintro ⟨cs, ha, hc⟩
    exact ⟨cs, ha, weighted_alignment_band weights hw K hm cs hc, hc⟩

theorem chosen_get {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) (i : Fin ys.length) :
    (ys.get i).1 = (groups.get ⟨i.val, by simpa [chosen_length h] using i.isLt⟩).length ∧
      (ys.get i).2 ∈ groups.get ⟨i.val, by simpa [chosen_length h] using i.isLt⟩ := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons g z gs zs hz ht ih =>
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simpa using hz
      | succ i =>
          have hi' : i < zs.length := by simpa using hi
          simpa using ih ⟨i, hi'⟩

/-- Concrete input copies. Different copies may have entirely different gap placements. -/
def copyGroups {A : Type*} {q n : ℕ} (weights : Fin q → ℕ)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A) :
    List (List (Fin n → Option A)) := List.ofFn fun i => List.ofFn (rows i)

def OriginalFeasible {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (K : ℕ) : Prop :=
  ∃ n, ∃ rows : (i : Fin q) → Fin (weights i) → Fin n → Option A,
    (∀ i j, decodeRow (rows i j) = words i) ∧
      pairCost hamming (copyGroups weights rows).flatten ≤ K

theorem expand_eq_flatten {R : Type*} (ys : List (ℕ × R)) :
    expand ys = (ys.map fun z => List.replicate z.1 z.2).flatten := by
  induction ys with
  | nil => rfl
  | cons z zs ih => rcases z with ⟨w, x⟩; simp [expand, ih]

theorem constant_copy_expansion {A : Type*} {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    (copyGroups weights (fun i _ => rows i)).flatten =
      expand (List.ofFn fun i => (weights i, rows i)) := by
  simp [copyGroups, expand_eq_flatten, List.map_ofFn, List.ofFn_const, Function.comp_def]

theorem copy_groups_positive {A : Type*} {q n : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A) :
    ∀ g ∈ copyGroups weights rows, g ≠ [] := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_ofFn, List.length_nil] at hlen
  exact (Nat.ne_of_gt (hw i)) hlen

/-- Extract one padded representative per concrete input class, in the input order. -/
theorem copy_representatives {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A)
    (hwords : ∀ i j, decodeRow (rows i j) = words i) :
    ∃ reps : Fin q → Fin n → Option A,
      (∀ i, decodeRow (reps i) = words i) ∧
      weightedCost hamming (List.ofFn fun i => (weights i, reps i)) ≤
        pairCost hamming (copyGroups weights rows).flatten := by
  have hsame : ∀ g ∈ copyGroups weights rows, ∀ x ∈ g, ∀ y ∈ g,
      decodeRow x = decodeRow y := by
    intro g hg x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    rw [hwords i j, hwords i k]
  obtain ⟨ys, hc, _, hcost⟩ := compress_alignment (copyGroups weights rows)
    (copy_groups_positive weights hw rows) hsame
  have hlen : ys.length = q := by simpa [copyGroups] using chosen_length hc
  let repIndex : Fin q → Fin ys.length := fun i => ⟨i.val, by simpa [hlen] using i.isLt⟩
  let reps : Fin q → Fin n → Option A := fun i => (ys.get (repIndex i)).2
  have hpoint (i : Fin q) : (ys.get (repIndex i)).1 = weights i ∧
      reps i ∈ List.ofFn (rows i) := by
    simpa [copyGroups, repIndex, reps] using chosen_get hc (repIndex i)
  have he : List.ofFn (fun i => (weights i, reps i)) = ys := by
    calc
      List.ofFn (fun i => (weights i, reps i)) =
          List.ofFn (fun i : Fin q => ys.get (repIndex i)) := by
        congr 1
        funext i
        exact Prod.ext (hpoint i).1.symm rfl
      _ = ys := by
        simpa [repIndex] using (List.ofFn_congr hlen ys.get).symm.trans (List.ofFn_get ys)
  refine ⟨reps, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hpoint i).2
    rw [← hj]
    exact hwords i j
  · simpa only [he] using hcost

theorem columns_original_feasible {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (K : ℕ)
    (cs : List (Fin q → Option A)) (ha : IsColumnAlignment words cs)
    (hc : columnsWeight weights cs ≤ K) : OriginalFeasible weights words K := by
  let rows : Fin q → Fin cs.length → Option A := fun i j => (cs.get j) i
  have he : rowsToColumns rows = cs := by
    change List.ofFn (fun j => fun i => (cs.get j) i) = cs
    exact List.ofFn_get cs
  have hw (i : Fin q) : decodeRow (rows i) = words i := by
    rw [← rows_to_columns_spell rows i, he]
    exact ha.2 i
  refine ⟨cs.length, (fun i _ => rows i), (fun i _ => hw i), ?_⟩
  rw [constant_copy_expansion, weighted_expansion hamming hamming_zero,
    ← rows_to_columns_cost, he]
  exact hc

/-- End-to-end correctness on all original copies, without synchronized-row,
    banded-path, or representation-conversion assumptions. -/
theorem normalized_original_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      OriginalFeasible weights words K := by
  rw [normalized_weighted_decision weights words hw hm K]
  constructor
  · rintro ⟨cs, ha, hc⟩
    exact columns_original_feasible weights words K cs ha hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    refine ⟨removeGapColumns (rowsToColumns reps), ?_, ?_⟩
    · have h := clean_rows_is_alignment reps
      simpa only [hr] using h
    · rw [clean_rows_cost]
      exact hrcost.trans hcost

/-- The actual number of distinct input words is bounded on every yes-instance. -/
theorem original_class_count {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hq : 2 ≤ q)
    (hdistinct : Function.Injective words) (K : ℕ)
    (hfeasible : OriginalFeasible weights words K) :
    q ≤ 2 * (K / (totalWeight weights - 1)) + 1 := by
  obtain ⟨n, rows, hwords, hcost⟩ := hfeasible
  obtain ⟨reps, hr, hc⟩ := copy_representatives weights words hw rows hwords
  have hpair : (List.ofFn fun i => (weights i, reps i)).Pairwise
      (fun a b => 1 ≤ hamming a.2 b.2) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    apply distinct_decoding_hamming decodeRow (reps i) (reps j)
    rw [hr i, hr j]
    exact fun h => (ne_of_lt hij) (hdistinct h)
  have hh := synchronized_class_bound hamming (List.ofFn fun i => (weights i, reps i)) K
    (by
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hw i)
    (by simpa using hq) hpair (hc.trans hcost)
  simpa [totalWeight, List.map_ofFn, Function.comp_def] using hh

/-- One DP table built for budget K gives the correct answer at every smaller
    threshold k, which certifies its returned minimum value, not just feasibility. -/
theorem normalized_original_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  rw [bellman_correct _ _ _ k (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    obtain ⟨cs, hs, hn, _, hcost, _⟩ := path_to_columns weights words
      (inBand (K / (totalWeight weights - 1))) hp (by simp [inBand])
    apply columns_original_feasible weights words k cs
    · exact ⟨hn, fun i => by simpa using (hs i).2.symm⟩
    · simpa only [hcost] using hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    let cs := removeGapColumns (rowsToColumns reps)
    have ha : IsColumnAlignment words cs := by
      simpa only [hr] using clean_rows_is_alignment reps
    have hc : columnsWeight weights cs ≤ k := by
      rw [show cs = removeGapColumns (rowsToColumns reps) from rfl, clean_rows_cost]
      exact hrcost.trans hcost
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (ha.2 i).symm⟩
    have hp := columns_to_path weights words (inBand (K / (totalWeight weights - 1)))
      cs (fun _ => 0) hs ha.1 (weighted_alignment_band weights hw K hm cs (hc.trans hk))
    have hlen := lattice_path_fuel weights words (inBand (K / (totalWeight weights - 1))) hp
    exact ⟨columnsWeight weights cs, cs.length, hp, hc, by simpa using hlen⟩

theorem odd_class_bound_tight (t : ℕ) (ht : 0 < t) :
    (t * (2 * t + 1)) / (2 * t) = t := by
  have hden : 0 < 2 * t := by omega
  apply le_antisymm
  · have hlt := (Nat.div_lt_iff_lt_mul hden).2
      (show t * (2 * t + 1) < (t + 1) * (2 * t) by nlinarith)
    omega
  · exact (Nat.le_div_iff_mul_le hden).2 (by nlinarith)

end NormalizedSPChallenge

/- Source module: Threshold -/

namespace NormalizedSPChallenge

/-- Every subthreshold of the same capped search has exact alignment semantics. -/
theorem banded_alignment_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ k := by
  rw [bellman_correct _ _ _ k (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    obtain ⟨cs, hs, hn, ha, hcost, _⟩ := path_to_columns weights words (inBand B) hp
      (by simp [inBand])
    refine ⟨cs, ⟨hn, ?_⟩, ha, ?_⟩
    · intro i
      simpa using (hs i).2.symm
    · simpa only [hcost] using hc
  · rintro ⟨cs, ⟨hn, hw⟩, ha, hc⟩
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (hw i).symm⟩
    have hp := columns_to_path weights words (inBand B) cs (fun _ => 0) hs hn ha
    have hf := lattice_path_fuel weights words (inBand B) hp
    exact ⟨columnsWeight weights cs, cs.length, hp, hc, by simpa using hf⟩

/-- Fix the searched band and cap at budget K. Every k≤K is still characterized
    by ordinary arbitrary alignments of all original input copies. -/
theorem normalized_original_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  rw [banded_alignment_threshold weights words _ K k hk]
  constructor
  · rintro ⟨cs, ha, _, hc⟩
    exact columns_original_feasible weights words k cs ha hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    let cs := removeGapColumns (rowsToColumns reps)
    have hc : columnsWeight weights cs ≤ k := by
      rw [show cs = removeGapColumns (rowsToColumns reps) from rfl, clean_rows_cost]
      exact hrcost.trans hcost
    refine ⟨cs, ?_, weighted_alignment_band weights hw K hm cs (hc.trans hk), hc⟩
    have ha := clean_rows_is_alignment reps
    simpa only [cs, hr] using ha

/-- On acceptance, the computed value is feasible and is no greater than any
    feasible budget for the original unrestricted alignment problem. -/
theorem normalized_original_optimal_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    let v := bellman
      (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
      (K + 1) (∑ i, (words i).length) (fun _ => 0)
    v ≤ K → OriginalFeasible weights words v ∧
      ∀ k, OriginalFeasible weights words k → v ≤ k := by
  intro v hv
  refine ⟨(normalized_original_threshold weights words hw hm K v hv).mp le_rfl, ?_⟩
  intro k hk
  by_cases hsmall : k ≤ K
  · exact (normalized_original_threshold weights words hw hm K k hsmall).mpr hk
  · omega

end NormalizedSPChallenge
