import BlockIndel.Defs

namespace BlockIndel

variable {S : Type*}

@[simp] theorem evaluate_nil (f : S → ℝ) : evaluate [] f = 0 := by
  simp [evaluate]

@[simp] theorem evaluate_cons (x : S × ℝ) (v : Packet S) (f : S → ℝ) :
    evaluate (x :: v) f = x.2 * f x.1 + evaluate v f := by
  simp [evaluate]

@[simp] theorem evaluate_append (v w : Packet S) (f : S → ℝ) :
    evaluate (v ++ w) f = evaluate v f + evaluate w f := by
  simp [evaluate]

@[simp] theorem variation_nil : variation ([] : Packet S) = 0 := by
  simp [variation]

@[simp] theorem variation_cons (x : S × ℝ) (v : Packet S) :
    variation (x :: v) = |x.2| + variation v := by
  simp [variation]

@[simp] theorem variation_append (v w : Packet S) :
    variation (v ++ w) = variation v + variation w := by
  simp [variation]

theorem variation_nonneg (v : Packet S) : 0 ≤ variation v := by
  induction v with
  | nil => simp
  | cons x v ih => simpa using add_nonneg (abs_nonneg x.2) ih

@[simp] theorem evaluate_scale (c : ℝ) (v : Packet S) (f : S → ℝ) :
    evaluate (scale c v) f = c * evaluate v f := by
  induction v with
  | nil => simp [scale]
  | cons x v ih => unfold scale at ih; simp [scale, ih]; ring

@[simp] theorem variation_scale (c : ℝ) (v : Packet S) :
    variation (scale c v) = |c| * variation v := by
  induction v with
  | nil => simp [scale]
  | cons x v ih => unfold scale at ih; simp [scale, ih, abs_mul]; ring

theorem evaluate_congr (v : Packet S) {f g : S → ℝ}
    (h : ∀ x ∈ v, f x.1 = g x.1) : evaluate v f = evaluate v g := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [evaluate_cons, evaluate_cons, h x (by simp), ih]
    intro z hz
    exact h z (by simp [hz])

theorem evaluate_zero (v : Packet S) : evaluate v (fun _ => 0) = 0 := by
  simp [evaluate]

theorem evaluate_add (v : Packet S) (f g : S → ℝ) :
    evaluate v (fun x => f x + g x) = evaluate v f + evaluate v g := by
  induction v with
  | nil => simp
  | cons x v ih => simp [ih]; ring

theorem evaluate_mul_right (v : Packet S) (f : S → ℝ) (c : ℝ) :
    evaluate v (fun x => f x * c) = evaluate v f * c := by
  induction v with
  | nil => simp
  | cons x v ih => simp [ih]; ring

theorem evaluate_step (Q : S → Packet S) (v : Packet S) (f : S → ℝ) :
    evaluate (step Q v) f = evaluate v (fun x => evaluate (Q x) f) := by
  induction v with
  | nil => simp [step]
  | cons x v ih => unfold step at ih; simp [step, ih]

theorem abs_evaluate_le (v : Packet S) (f : S → ℝ)
    (hf : ∀ x ∈ v, |f x.1| ≤ 1) : |evaluate v f| ≤ variation v := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [evaluate_cons, variation_cons]
    calc
      |x.2 * f x.1 + evaluate v f| ≤ |x.2 * f x.1| + |evaluate v f| := abs_add_le _ _
      _ ≤ |x.2| * 1 + variation v := by
        rw [abs_mul]
        gcongr
        · exact hf x (by simp)
        · exact ih (fun z hz => hf z (by simp [hz]))
      _ = |x.2| + variation v := by ring

theorem variation_step_le (Q : S → Packet S) (v : Packet S) (R : ℝ)
    (h : ∀ x ∈ v, variation (Q x.1) ≤ R) :
    variation (step Q v) ≤ variation v * R := by
  induction v with
  | nil => simp [step]
  | cons x v ih =>
    simp only [step, List.flatMap_cons, variation_append, variation_scale, variation_cons]
    calc
      |x.2| * variation (Q x.1) + variation (step Q v)
          ≤ |x.2| * R + variation v * R := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h x (by simp)) (abs_nonneg _))
          (ih (fun z hz => h z (by simp [hz])))
      _ = (|x.2| + variation v) * R := by ring

theorem bounded_scale (height : S → ℕ) {M : ℕ} {v : Packet S} (c : ℝ)
    (h : BoundedBy height M v) : BoundedBy height M (scale c v) := by
  rintro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  exact h z hz

theorem bounded_step (height : S → ℕ) (Q : S → Packet S) (M B : ℕ) (v : Packet S)
    (hv : BoundedBy height M v)
    (hQ : ∀ x e, e ∈ Q x → height e.1 ≤ height x + B) :
    BoundedBy height (M + B) (step Q v) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
  exact (hQ x.1 z hz).trans (Nat.add_le_add_right (hv x hx) B)

theorem bounded_powers (height : S → ℕ) (Q : S → Packet S) (M B : ℕ) (v : Packet S)
    (hv : BoundedBy height M v)
    (hQ : ∀ x e, e ∈ Q x → height e.1 ≤ height x + B) (k : ℕ) :
    BoundedBy height (M + k * B) (powers Q v k) := by
  induction k with
  | zero => simpa [powers] using hv
  | succ k ih =>
    simpa [powers, Nat.succ_mul, Nat.add_assoc] using
      bounded_step height Q (M + k * B) B (powers Q v k) ih hQ

theorem EventGenerator.rate_nonnegative (G : EventGenerator S) (x : S) : 0 ≤ G.rate x := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact G.rate_nonneg x e he

theorem EventGenerator.row_variation (G : EventGenerator S) (x : S) :
    variation (G.row x) = 2 * G.rate x := by
  have hv : ∀ v : Packet S, (∀ e ∈ v, 0 ≤ e.2) →
      variation v = (v.map Prod.snd).sum := by
    intro v
    induction v with
    | nil => simp
    | cons e v ih =>
      intro hn
      simp only [variation_cons, List.map_cons, List.sum_cons,
        abs_of_nonneg (hn e (by simp))]
      rw [ih (fun z hz => hn z (by simp [hz]))]
  have h : variation (G.events x) = G.rate x := by
    exact hv (G.events x) (G.rate_nonneg x)
  simp [EventGenerator.row, h, abs_neg, abs_of_nonneg (G.rate_nonnegative x)] <;> ring

theorem growth_row_bound {G : EventGenerator S} {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (x : S) :
    variation (G.row x) ≤ 2 * C * (1 + (G.height x : ℝ)) := by
  rw [G.row_variation]
  linarith [hG.2.1 x]

theorem growth_row_support {G : EventGenerator S} {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (x : S) (e : S × ℝ) (he : e ∈ G.row x) :
    G.height e.1 ≤ G.height x + B := by
  rcases List.mem_cons.mp he with rfl | he
  · simp
  · exact hG.2.2 x e he

theorem growthProduct_nonneg {C : ℝ} (hC : 0 ≤ C) (M B k : ℕ) :
    0 ≤ growthProduct C M B k := by
  induction k with
  | zero => simp [growthProduct]
  | succ k ih =>
    unfold growthProduct
    positivity

theorem powers_variation_product {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤ variation v * growthProduct C M B k := by
  induction k with
  | zero => simp [powers, growthProduct]
  | succ k ih =>
    have hs := bounded_powers G.height G.row M B v hv (growth_row_support hG) k
    have hR : 0 ≤ 2 * C * (1 + (M : ℝ) + (k : ℝ) * B) := by
      have := hG.1.le
      positivity
    calc
      variation (powers G.row v (k + 1))
          ≤ variation (powers G.row v k) * (2 * C * (1 + (M : ℝ) + (k : ℝ) * B)) := by
        apply variation_step_le
        intro x hx
        calc
          variation (G.row x.1) ≤ 2 * C * (1 + (G.height x.1 : ℝ)) := growth_row_bound hG x.1
          _ ≤ 2 * C * (1 + (M : ℝ) + (k : ℝ) * B) := by
            have hlen : (G.height x.1 : ℝ) ≤ M + k * B := by exact_mod_cast hs x hx
            apply mul_le_mul_of_nonneg_left
            · linarith
            · exact mul_nonneg (by norm_num) hG.1.le
      _ ≤ (variation v * growthProduct C M B k) *
          (2 * C * (1 + (M : ℝ) + (k : ℝ) * B)) := mul_le_mul_of_nonneg_right ih hR
      _ = variation v * growthProduct C M B (k + 1) := by rw [growthProduct]; ring

theorem derivativeScale_pos {C : ℝ} (hC : 0 < C) (M B : ℕ) :
    0 < derivativeScale C M B := by unfold derivativeScale; positivity

theorem growthProduct_factorial {C : ℝ} (hC : 0 ≤ C) (M B k : ℕ) :
    growthProduct C M B k ≤ (derivativeScale C M B) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp [growthProduct]
  | succ k ih =>
    have hb : 2 * C * (1 + (M : ℝ) + (k : ℝ) * B)
        ≤ derivativeScale C M B * ((k : ℝ) + 1) := by
      unfold derivativeScale
      have haux : 1 + (M : ℝ) + (k : ℝ) * B
          ≤ ((M : ℝ) + B + 1) * ((k : ℝ) + 1) := by
        have hrem : 0 ≤ (M : ℝ) * (k : ℝ) + (k : ℝ) + (B : ℝ) := by positivity
        nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left haux (show 0 ≤ 2 * C by positivity)
    have ha : 0 ≤ 2 * C * (1 + (M : ℝ) + (k : ℝ) * B) := by positivity
    rw [growthProduct]
    calc
      growthProduct C M B k * (2 * C * (1 + (M : ℝ) + (k : ℝ) * B))
          ≤ ((derivativeScale C M B) ^ k * (k.factorial : ℝ)) *
            (derivativeScale C M B * ((k : ℝ) + 1)) := by
        apply mul_le_mul ih hb ha
        unfold derivativeScale
        positivity
      _ = (derivativeScale C M B) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring

theorem powers_variation_factorial {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  calc
    variation (powers G.row v k) ≤ variation v * growthProduct C M B k :=
      powers_variation_product hG v hv k
    _ ≤ variation v * (derivativeScale C M B ^ k * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (growthProduct_factorial hG.1.le M B k) (variation_nonneg v)
    _ = _ := by ring

end BlockIndel
