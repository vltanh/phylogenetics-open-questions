module

public import B2Variance.FiniteSums

@[expose] public section

namespace B2Variance

theorem leaves_eq_nodes_add_one (t : Tree) : leaves t = nodes t + 1 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp only [leaves, nodes, ha, hb]; omega

theorem grow_length (t : Tree) : (grow t).length = leaves t := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp [grow, leaves, ha, hb]

theorem grow_nodes (t u : Tree) (h : u ∈ grow t) : nodes u = nodes t + 1 := by
  induction t generalizing u with
  | leaf =>
    simp only [grow, List.mem_singleton] at h
    subst u
    rfl
  | fork a b ha hb =>
    simp only [grow, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp only [nodes, ha v hv]; omega
    · simp only [nodes, hb v hv]; omega

theorem total_affine {α : Type*} (xs : List α) (f : α → ℚ) (a b : ℚ) :
    total xs (fun x => a + b * f x) = xs.length * a + b * total xs f := by
  rw [total_add, total_const, total_mul]

theorem total_square_affine {α : Type*} (xs : List α) (f : α → ℚ) (a b : ℚ) :
    total xs (fun x => (a + b * f x) ^ 2) =
      xs.length * a ^ 2 + 2 * a * b * total xs f +
        b ^ 2 * total xs (fun x => f x ^ 2) := by
  have h : (fun x => (a + b * f x) ^ 2) =
      (fun x => a ^ 2 + (2 * a * b) * f x + b ^ 2 * f x ^ 2) := by
    funext x; ring
  rw [h, total_add, total_add, total_const, total_mul, total_mul]

/-- Exact one-step first and collision moments, summed over all leaf choices. -/
theorem growth_moments (t : Tree) :
    total (grow t) entropy = (leaves t : ℚ) * entropy t + 1 ∧
    total (grow t) collision = ((leaves t : ℚ) - 1 / 2) * collision t ∧
    total (grow t) (fun u => entropy u ^ 2) =
      (leaves t : ℚ) * entropy t ^ 2 + 2 * entropy t + collision t := by
  induction t with
  | leaf => norm_num [grow, total, leaves, entropy, collision]
  | fork a b ha hb =>
    rcases ha with ⟨ha1, ha2, ha3⟩
    rcases hb with ⟨hb1, hb2, hb3⟩
    have ea : (fun u => entropy (.fork u b)) =
        (fun u => (1 + entropy b / 2) + (1 / 2 : ℚ) * entropy u) := by
      funext u; simp only [entropy]; ring
    have eb : (fun u => entropy (.fork a u)) =
        (fun u => (1 + entropy a / 2) + (1 / 2 : ℚ) * entropy u) := by
      funext u; simp only [entropy]; ring
    have qa : (fun u => collision (.fork u b)) =
        (fun u => collision b / 4 + (1 / 4 : ℚ) * collision u) := by
      funext u; simp only [collision]; ring
    have qb : (fun u => collision (.fork a u)) =
        (fun u => collision a / 4 + (1 / 4 : ℚ) * collision u) := by
      funext u; simp only [collision]; ring
    have e2a : (fun u => entropy (.fork u b) ^ 2) =
        (fun u => ((1 + entropy b / 2) + (1 / 2 : ℚ) * entropy u) ^ 2) := by
      funext u; rw [congrFun ea u]
    have e2b : (fun u => entropy (.fork a u) ^ 2) =
        (fun u => ((1 + entropy a / 2) + (1 / 2 : ℚ) * entropy u) ^ 2) := by
      funext u; rw [congrFun eb u]
    simp only [grow, total_append, total_map]
    rw [ea, eb, qa, qb, e2a, e2b]
    simp only [total_affine, total_square_affine, grow_length, ha1, ha2, ha3,
      hb1, hb2, hb3, leaves, entropy, collision, Nat.cast_add]
    constructor
    · ring
    constructor <;> ring

theorem yule_congr_on (n : ℕ) {f g : Tree → ℚ}
    (h : ∀ t, nodes t = n → f t = g t) : yule n f = yule n g := by
  induction n generalizing f g with
  | zero => exact h .leaf rfl
  | succ n ih =>
    apply ih
    intro t ht
    apply congrArg (fun z : ℚ => z / (n + 1 : ℚ))
    apply total_congr
    intro u hu
    exact h u (by rw [grow_nodes t u hu, ht])

theorem yule_add (n : ℕ) (f g : Tree → ℚ) :
    yule n (fun t => f t + g t) = yule n f + yule n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [yule, total_add, add_div, ih]

theorem yule_mul (n : ℕ) (c : ℚ) (f : Tree → ℚ) :
    yule n (fun t => c * f t) = c * yule n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [yule, total_mul, mul_div_assoc, ih]

theorem yule_div (n : ℕ) (f : Tree → ℚ) (c : ℚ) :
    yule n (fun t => f t / c) = yule n f / c := by
  simpa only [div_eq_mul_inv, mul_comm] using yule_mul n c⁻¹ f

theorem yule_const (n : ℕ) (c : ℚ) : yule n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change yule n (fun t => total (grow t) (fun _ => c) / (n + 1 : ℚ)) = c
    calc
      _ = yule n (fun _ => c) := by
        apply yule_congr_on
        intro t ht
        rw [total_const, grow_length, leaves_eq_nodes_add_one, ht]
        push_cast
        have hn : (n + 1 : ℚ) ≠ 0 := by positivity
        field_simp
      _ = c := ih

theorem yule_mean_step (n : ℕ) :
    yule (n + 1) entropy = yule n entropy + 1 / (n + 1 : ℚ) := by
  change yule n (fun t => total (grow t) entropy / (n + 1 : ℚ)) = _
  calc
    _ = yule n (fun t => entropy t + 1 / (n + 1 : ℚ)) := by
      apply yule_congr_on
      intro t ht
      rw [(growth_moments t).1, leaves_eq_nodes_add_one, ht]
      push_cast
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [yule_add, yule_const]

theorem yule_collision_step (n : ℕ) :
    yule (n + 1) collision = (1 - 1 / (2 * (n + 1 : ℚ))) * yule n collision := by
  change yule n (fun t => total (grow t) collision / (n + 1 : ℚ)) = _
  calc
    _ = yule n (fun t => (1 - 1 / (2 * (n + 1 : ℚ))) * collision t) := by
      apply yule_congr_on
      intro t ht
      rw [(growth_moments t).2.1, leaves_eq_nodes_add_one, ht]
      push_cast
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      field_simp
    _ = _ := yule_mul _ _ _

theorem yule_square_step (n : ℕ) :
    yule (n + 1) (fun t => entropy t ^ 2) =
      yule n (fun t => entropy t ^ 2) +
        2 * yule n entropy / (n + 1 : ℚ) + yule n collision / (n + 1 : ℚ) := by
  change yule n (fun t => total (grow t) (fun u => entropy u ^ 2) / (n + 1 : ℚ)) = _
  calc
    _ = yule n (fun t => entropy t ^ 2 +
        2 * entropy t / (n + 1 : ℚ) + collision t / (n + 1 : ℚ)) := by
      apply yule_congr_on
      intro t ht
      rw [(growth_moments t).2.2, leaves_eq_nodes_add_one, ht]
      push_cast
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [yule_add, yule_add, yule_div, yule_div, yule_mul]

theorem yule_variance_step (n : ℕ) :
    variance (yule (n + 1)) = variance (yule n) +
      yule n collision / (n + 1 : ℚ) - 1 / (n + 1 : ℚ) ^ 2 := by
  simp only [variance, yule_mean_step, yule_square_step]
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hn]; ring

theorem centralFactor_step (n : ℕ) :
    centralFactor (n + 1) = (1 - 1 / (2 * (n + 1 : ℚ))) * centralFactor n := by
  have h : (n + 1 : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * n + 1 : ℚ) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  have hp : (4 : ℚ) ^ n ≠ 0 := by positivity
  unfold centralFactor
  rw [pow_succ]
  field_simp [hn, hp]
  nlinarith [h]

theorem yule_collision (n : ℕ) : yule n collision = centralFactor n := by
  induction n with
  | zero => norm_num [yule, collision, centralFactor]
  | succ n ih => rw [yule_collision_step, ih, centralFactor_step]

theorem yule_mean (n : ℕ) : yule n entropy = B2Variance.harmonic n := by
  induction n with
  | zero => simp [yule, entropy, harmonic]
  | succ n ih => rw [yule_mean_step, ih]; simp [harmonic, Finset.sum_range_succ]

/-- The closed finite-size Yule variance, with n+1 leaves. -/
theorem yule_variance (n : ℕ) :
    variance (yule n) = 2 - 2 * centralFactor n - harmonic2 n := by
  induction n with
  | zero => norm_num [variance, yule, entropy, centralFactor, harmonic2]
  | succ n ih =>
    rw [yule_variance_step, ih, yule_collision, centralFactor_step]
    simp only [harmonic2, Finset.sum_range_succ]
    have hn : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hn]; ring

end B2Variance
