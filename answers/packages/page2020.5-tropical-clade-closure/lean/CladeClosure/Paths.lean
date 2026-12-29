import CladeClosure.JointDefs
import CladeClosure.Maxima

namespace CladeClosure

variable {V : Type*}

theorem backValid_split (E : V → V → Prop) (v a : V) (p q : List V) :
    backValid E v (p ++ a :: q) ↔
      backValid E v (p ++ [a]) ∧ backValid E a q := by
  induction p generalizing v with
  | nil => simp [backValid]
  | cons b p ih => simp [backValid, ih, and_assoc]

theorem backWeight_split (w : V → V → ℝ) (v a : V) (p q : List V) :
    backWeight w v (p ++ a :: q) =
      backWeight w v (p ++ [a]) + backWeight w a q := by
  induction p generalizing v with
  | nil => simp [backWeight]
  | cons b p ih => simp [backWeight, ih, add_assoc]

theorem path_inequality (E : V → V → Prop) (w : V → V → ℝ)
    (x : V → ℝ) (hx : EdgePotential E w x) (v a : V) (p : List V)
    (hp : backValid E v (p ++ [a])) :
    backWeight w v (p ++ [a]) ≤ x v - x a := by
  induction p generalizing v with
  | nil =>
      have he := hx a v hp.1
      simpa [backWeight] using he
  | cons b p ih =>
      have he := hx b v hp.1
      have ht := ih b hp.2
      simp only [List.cons_append, backWeight]
      linarith

theorem potential_no_positive_cycles (E : V → V → Prop) (w : V → V → ℝ)
    (x : V → ℝ) (hx : EdgePotential E w x) : NoPositiveSimpleCycles E w := by
  intro v p _ hp
  simpa using path_inequality E w x hx v v p hp

theorem path_potential_edge [Fintype V] (E : V → V → Prop) (w : V → V → ℝ)
    (hc : NoPositiveSimpleCycles E w) : EdgePotential E w (pathPotential E w) := by
  classical
  intro a b hab
  rcases finiteMax_attained (fun p : SimpleBackPath E a => backWeight w a p.1.1)
    with ⟨p, hp⟩
  have hpdef : pathPotential E w a = backWeight w a p.1.1 := hp
  have hnod : (a :: p.1.1).Nodup := List.nodup_cons.mpr ⟨p.2.1, p.1.2⟩
  by_cases hmem : b ∈ a :: p.1.1
  · obtain ⟨s, t, hsplit⟩ := List.mem_iff_append.mp hmem
    have hnod' : (s ++ b :: t).Nodup := hsplit ▸ hnod
    have hnt : (b :: t).Nodup := hnod'.of_append_right
    have hns : s.Nodup := hnod'.of_append_left
    have hnbs : b ∉ s := by
      intro hbs
      have hd := hnod'.disjoint
      exact hd hbs (by simp)
    have hwhole : backValid E b (s ++ b :: t) := by
      rw [← hsplit]
      exact ⟨hab, p.2.2⟩
    have hs := (backValid_split E b b s t).mp hwhole
    have hcycle := hc b s (List.nodup_cons.mpr ⟨hnbs, hns⟩) hs.1
    let q : SimpleBackPath E b :=
      ⟨⟨t, hnt.of_cons⟩, ⟨(List.nodup_cons.mp hnt).1, hs.2⟩⟩
    have hbound := le_finiteMax (fun q : SimpleBackPath E b => backWeight w b q.1.1) q
    have hweight : w a b + backWeight w a p.1.1 =
        backWeight w b (s ++ [b]) + backWeight w b t := by
      rw [← backWeight_split]
      rw [← hsplit]
      rfl
    change backWeight w b t ≤ pathPotential E w b at hbound
    linarith
  · let q : SimpleBackPath E b := ⟨⟨a :: p.1.1, hnod⟩, ⟨hmem, hab, p.2.2⟩⟩
    have hbound := le_finiteMax (fun q : SimpleBackPath E b => backWeight w b q.1.1) q
    change w a b + backWeight w a p.1.1 ≤ pathPotential E w b at hbound
    linarith

theorem cycle_criterion [Fintype V] (E : V → V → Prop) (w : V → V → ℝ) :
    (∃ x, EdgePotential E w x) ↔ NoPositiveSimpleCycles E w := by
  constructor
  · rintro ⟨x, hx⟩
    exact potential_no_positive_cycles E w x hx
  · intro hc
    exact ⟨pathPotential E w, path_potential_edge E w hc⟩

theorem backWeight_bound (E : V → V → Prop) (w : V → V → ℝ) (B : ℝ)
    (hw : ∀ a b, E a b → w a b ≤ B) (v : V) (p : List V)
    (hp : backValid E v p) : backWeight w v p ≤ (p.length : ℝ) * B := by
  induction p generalizing v with
  | nil => simp [backWeight]
  | cons a p ih =>
      have he := hw a v hp.1
      have ht := ih a hp.2
      simp only [backWeight, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

theorem path_potential_bounds [Fintype V] (E : V → V → Prop)
    (w : V → V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ a b, E a b → w a b ≤ B) (v : V) :
    0 ≤ pathPotential E w v ∧
      pathPotential E w v ≤ ((Fintype.card V : ℝ) - 1) * B := by
  classical
  constructor
  · let p : SimpleBackPath E v := ⟨⟨[], by simp⟩, by simp [backValid]⟩
    have h := le_finiteMax (fun p : SimpleBackPath E v => backWeight w v p.1.1) p
    simpa [pathPotential, p, backWeight] using h
  · apply finiteMax_le
    intro p
    have hbound := backWeight_bound E w B hw v p.1.1 p.2.2
    have hnod : (v :: p.1.1).Nodup := List.nodup_cons.mpr ⟨p.2.1, p.1.2⟩
    have hlen := hnod.length_le_card
    have hcast : (p.1.1.length : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hlen
    nlinarith

theorem backWeight_cast (w : V → V → ℤ) (v : V) (p : List V) :
    backWeight (fun a b => (w a b : ℝ)) v p = ((backWeight w v p : ℤ) : ℝ) := by
  induction p generalizing v with
  | nil => simp [backWeight]
  | cons a p ih => simp [backWeight, ih]

theorem relaxed_path_inequality (E : V → V → Prop) (w : V → V → ℝ)
    (x : V → ℝ) (ε : ℝ)
    (hx : ∀ a b, E a b → w a b ≤ x b - x a + ε)
    (v a : V) (p : List V) (hp : backValid E v (p ++ [a])) :
    backWeight w v (p ++ [a]) ≤ x v - x a + ((p.length : ℝ) + 1) * ε := by
  induction p generalizing v with
  | nil => simpa [backWeight] using hx a v hp.1
  | cons b p ih =>
      have he := hx b v hp.1
      have ht := ih b hp.2
      simp only [List.cons_append, backWeight, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

theorem integer_relaxation [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (Fintype.card V : ℝ) * ε < 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) ≤ x b - x a + ε) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ)) y := by
  apply (cycle_criterion E (fun a b => (w a b : ℝ))).mpr
  intro v p hnod hp
  have hpath := relaxed_path_inequality E (fun a b => (w a b : ℝ)) x ε hx v v p hp
  have hlen : (p.length : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hnod.length_le_card
  have hlt : ((backWeight w v (p ++ [v]) : ℤ) : ℝ) < 1 := by
    rw [backWeight_cast] at hpath
    nlinarith
  have hint : backWeight w v (p ++ [v]) ≤ 0 := by
    have : backWeight w v (p ++ [v]) < (1 : ℤ) := by exact_mod_cast hlt
    omega
  rw [backWeight_cast]
  exact_mod_cast hint

theorem strict_path_inequality (E : V → V → Prop) (w : V → V → ℝ)
    (x : V → ℝ) (hx : ∀ a b, E a b → w a b < x b - x a)
    (v a : V) (p : List V) (hp : backValid E v (p ++ [a])) :
    backWeight w v (p ++ [a]) < x v - x a := by
  induction p generalizing v with
  | nil => simpa [backWeight] using hx a v hp.1
  | cons b p ih =>
      have he := hx b v hp.1
      have ht := ih b hp.2
      simp only [List.cons_append, backWeight]
      linarith

theorem backWeight_shift_all (w : V → V → ℝ) (δ : ℝ) (v : V) (p : List V) :
    backWeight (fun a b => w a b + δ) v p = backWeight w v p + (p.length : ℝ) * δ := by
  induction p generalizing v with
  | nil => simp [backWeight]
  | cons a p ih =>
      rw [backWeight, backWeight, ih]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

theorem integer_strict_uniform [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (Fintype.card V : ℝ) * δ ≤ 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) < x b - x a) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ) + δ) y := by
  apply (cycle_criterion E (fun a b => (w a b : ℝ) + δ)).mpr
  intro v p hnod hp
  have hlt := strict_path_inequality E (fun a b => (w a b : ℝ)) x hx v v p hp
  rw [backWeight_cast] at hlt
  have hlt0 : ((backWeight w v (p ++ [v]) : ℤ) : ℝ) < 0 := by simpa only [sub_self] using hlt
  have hz : backWeight w v (p ++ [v]) ≤ -1 := by
    have : backWeight w v (p ++ [v]) < (0 : ℤ) := by exact_mod_cast hlt0
    omega
  have hreal : ((backWeight w v (p ++ [v]) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hz
  have hlen : (p.length : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hnod.length_le_card
  rw [backWeight_shift_all, backWeight_cast]
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  nlinarith

end CladeClosure
