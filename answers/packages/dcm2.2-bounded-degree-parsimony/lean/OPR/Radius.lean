module

public import OPR.Main
public import OPR.Sparsity

@[expose] public section

namespace OPR

variable {α β : Type}

private theorem map_resolve (m : Mode) (p q t : BTree α) (f : α → β) :
    (resolve m p q t).map f = resolve m (p.map f) (q.map f) (t.map f) := by
  cases m <;> rfl

private theorem resolve_message_congr (m : Mode) (p q t u : BTree Bool)
    (h : fitch t = fitch u) :
    fitch (resolve m p q t) = fitch (resolve m p q u) := by
  cases m <;> simp [resolve, fitch, h]

/-- `lem:influence` A mixed cherry removes local dependence on the mode. -/
theorem passive_resolve (χ : BinaryCharacter α) (v : α) (m k : Mode)
    (t : BTree Bool) (h : active χ v = false) :
    fitch (resolve m ((cherry v false).map χ) ((cherry v true).map χ) t) =
      fitch (resolve k ((cherry v false).map χ) ((cherry v true).map χ) t) := by
  cases h00 : χ (.cherry v false false) <;>
    cases h01 : χ (.cherry v false true) <;>
    cases h10 : χ (.cherry v true false) <;>
    cases h11 : χ (.cherry v true true) <;>
    simp [active, h00, h01, h10, h11] at h
  all_goals first | contradiction | skip
  all_goals
    cases ht : fitch t with
    | mk s S => cases S <;> cases m <;> cases k <;>
      simp [resolve, cherry, BTree.map, fitch, h00, h01, h10, h11, combine, ht] <;>
      omega

/-- The entire Fitch message depends only on choices at active variables. -/
theorem comb_agree_active (vars : List α) (χ : BinaryCharacter α) (ρ σ : α → Mode)
    (h : ∀ v ∈ vars, active χ v = true → ρ v = σ v) :
    fitch ((comb vars ρ).map χ) = fitch ((comb vars σ).map χ) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    have hi := ih (fun w hw => h w (by simp [hw]))
    simp only [comb, map_resolve]
    rw [resolve_message_congr _ _ _ _ _ hi]
    cases ha : active χ v with
    | false => exact passive_resolve χ v (ρ v) (σ v) _ ha
    | true => rw [h v (by simp) ha]

/-- `lem:influence` The site score depends only on choices at active variables. -/
theorem site_agree_active (vars : List α) (χ : BinaryCharacter α) (ρ σ : α → Mode)
    (h : ∀ v ∈ vars, active χ v = true → ρ v = σ v) :
    siteScore vars χ ρ = siteScore vars χ σ := by
  have hi := comb_agree_active vars χ ρ σ h
  simp [siteScore, tree, BTree.map, fitch, hi]

private theorem active_cherry_distance (χ : BinaryCharacter α) (v : α) :
    (if active χ v then 2 else 0) ≤
      ((skeletonCherry v false).leaves.filter (fun a => χ a != background a)).length +
      ((skeletonCherry v true).leaves.filter (fun a => χ a != background a)).length := by
  cases h00 : χ (.cherry v false false) <;>
    cases h01 : χ (.cherry v false true) <;>
    cases h10 : χ (.cherry v true false) <;>
    cases h11 : χ (.cherry v true true) <;>
    simp [active, skeletonCherry, Skeleton.leaves, background, character,
      h00, h01, h10, h11]

private theorem active_comb_distance (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤
      ((skeletonComb vars).leaves.filter (fun a => χ a != background a)).length := by
  induction vars with
  | nil => simp [activeVars]
  | cons v vs ih =>
    have hv := active_cherry_distance χ v
    change 2 * (activeVars (v :: vs) χ).length ≤
      (((skeletonCherry v false).leaves ++ (skeletonCherry v true).leaves ++
        (skeletonComb vs).leaves).filter (fun a => χ a != background a)).length
    simp only [List.filter_append, List.length_append]
    cases ha : active χ v <;>
      simp [activeVars, ha] at ih hv ⊢ <;> omega

/-- `lem:influence` Every active variable consumes at least two differences. -/
theorem active_distance_bound (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ := by
  have h := active_comb_distance vars χ
  unfold siteDistance
  change 2 * (activeVars vars χ).length ≤
    (([Taxon.left] ++ (skeletonComb vars).leaves).filter
      (fun a => χ a != background a)).length
  simp only [List.filter_append, List.length_append]
  omega

/-- Distance at most three guarantees a unary (or constant) character objective. -/
theorem radius_three_unary (vars : List α) (χ : BinaryCharacter α)
    (h : siteDistance vars χ ≤ 3) : (activeVars vars χ).length ≤ 1 := by
  have := active_distance_bound vars χ
  omega

theorem clause_site_distance (vars : List α) (c : Clause α) :
    siteDistance vars (character c) = 2 * clauseSize vars c :=
  character_distance_formula vars c

private theorem head_of_length_le_one {xs : List α} (h : xs.length ≤ 1)
    {v : α} (hv : v ∈ xs) : xs.head? = some v := by
  cases xs with
  | nil => simp at hv
  | cons a xs =>
    have hl : xs.length + 1 ≤ 1 := h
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    have he : v = a := by simpa using hv
    subst v
    rfl

/-- Every unary character is represented exactly by its three compiled scores. -/
theorem site_compiles (vars : List α) (χ : BinaryCharacter α)
    (h : (activeVars vars χ).length ≤ 1) (ρ : α → Mode) :
    siteScore vars χ ρ = rowValue (compileCharacter vars χ) ρ := by
  have ht (m : Mode) :
      modeTable (siteScore vars χ (fun _ => .positive))
        (siteScore vars χ (fun _ => .negative))
        (siteScore vars χ (fun _ => .neutral)) m = siteScore vars χ (fun _ => m) := by
    cases m <;> rfl
  unfold rowValue compileCharacter
  simp only [ht]
  apply site_agree_active
  intro v hv ha
  have hm : v ∈ activeVars vars χ := by simp [activeVars, hv, ha]
  rw [head_of_length_le_one h hm]

theorem compile_owner_mem (vars : List α) (χ : BinaryCharacter α) {v : α}
    (h : (compileCharacter vars χ).owner = some v) : v ∈ vars := by
  have := List.mem_of_head? h
  exact (List.mem_filter.mp this).1

theorem profile_compiles (vars : List α) (cs : List (BinaryCharacter α))
    (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1) (ρ : α → Mode) :
    binaryProfileScore cs (tree vars ρ) = rowScore (compileProfile vars cs) ρ := by
  induction cs with
  | nil => rfl
  | cons χ cs ih =>
    have hh := site_compiles vars χ (h χ (by simp)) ρ
    have ht := ih (fun ψ hψ => h ψ (by simp [hψ]))
    simp only [binaryProfileScore, rowScore, compileProfile, List.map_cons,
      List.sum_cons] at ht ⊢
    change siteScore vars χ ρ + _ = _
    rw [hh, ht]

theorem bestMode_le (f : Mode → Nat) (m : Mode) : f (bestMode f) ≤ f m := by
  unfold bestMode
  split <;> split <;> cases m <;> omega

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_map_zero (xs : List α) : (xs.map (fun _ => 0)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_indicator [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (v : α) (f : α → Nat) :
    (vars.map (fun w => if v = w then f w else 0)).sum =
      if v ∈ vars then f v else 0 := by
  induction vars with
  | nil => simp
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp hn
    have hh := ih hnd.2
    by_cases he : v = w
    · subst v
      simp [hnd.1, hh]
    · simp [he, hh]

private theorem single_row_decomposition [DecidableEq α] (vars : List α)
    (hn : vars.Nodup) (r : CharacterRow α) (ρ : α → Mode)
    (h : ∀ v, r.owner = some v → v ∈ vars) :
    rowValue r ρ = (if r.owner.isNone then r.costs .neutral else 0) +
      (vars.map (fun v => if r.owner = some v then r.costs (ρ v) else 0)).sum := by
  cases he : r.owner with
  | none => simp [rowValue, he, sum_map_zero]
  | some v =>
    have hv := h v he
    simp only [rowValue, he, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Option.some.injEq]
    rw [sum_indicator vars hn v (fun w => r.costs (ρ w))]
    simp [hv]

/-- `thm:unary` The objective of compiled rows divides into a constant and unary buckets. -/
theorem row_decomposition [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (rows : List (CharacterRow α)) (ρ : α → Mode)
    (h : ∀ r ∈ rows, ∀ v, r.owner = some v → v ∈ vars) :
    rowScore rows ρ = constantCost rows +
      (vars.map (fun v => bucketCost rows v (ρ v))).sum := by
  induction rows with
  | nil => simp [rowScore, constantCost, bucketCost, sum_map_zero]
  | cons r rows ih =>
    have hr := single_row_decomposition vars hn r ρ (h r (by simp))
    have ht := ih (fun s hs => h s (by simp [hs]))
    simp only [rowScore, constantCost, bucketCost, List.map_cons, List.sum_cons] at ht ⊢
    rw [sum_map_add]
    omega

private theorem sum_map_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `thm:unary` Coordinatewise minimization optimizes all rows with listed owners. -/
theorem optimizeRows_correct [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (rows : List (CharacterRow α))
    (h : ∀ r ∈ rows, ∀ v, r.owner = some v → v ∈ vars) (ρ : α → Mode) :
    rowScore rows (optimizeRows rows) ≤ rowScore rows ρ := by
  rw [row_decomposition vars hn rows _ h, row_decomposition vars hn rows _ h]
  apply Nat.add_le_add_left
  apply sum_map_le
  intro v _
  exact bestMode_le _ _

theorem optimizeProfile_correct [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) :
    binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤
      binaryProfileScore cs (tree vars ρ) := by
  rw [profile_compiles vars cs h, profile_compiles vars cs h]
  apply optimizeRows_correct vars hn
  intro r hr v hv
  obtain ⟨χ, _, he⟩ := List.mem_map.mp hr
  subst r
  exact compile_owner_mem vars χ hv

theorem radius_three_optimizer [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (ρ : α → Mode) :
    binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤
      binaryProfileScore cs (tree vars ρ) :=
  optimizeProfile_correct vars hn cs (fun χ hχ => radius_three_unary vars χ (h χ hχ)) ρ

theorem profile_decomposition [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) :
    binaryProfileScore cs (tree vars ρ) = constantCost (compileProfile vars cs) +
      (vars.map (fun v => bucketCost (compileProfile vars cs) v (ρ v))).sum := by
  rw [profile_compiles vars cs h]
  apply row_decomposition vars hn
  intro r hr v hv
  obtain ⟨χ, _, he⟩ := List.mem_map.mp hr
  subst r
  exact compile_owner_mem vars χ hv

theorem binary_profile_lower {cs : List (BinaryCharacter α)} {t : BTree (Taxon α)}
    (es : BinaryProfileExtension cs t) : binaryProfileScore cs t ≤ es.cost := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have he := fitch_lower e
    simp only [binaryProfileScore, BinaryProfileExtension.cost,
      List.map_cons, List.sum_cons] at *
    omega

theorem binary_profile_attains (cs : List (BinaryCharacter α)) (t : BTree (Taxon α)) :
    ∃ es : BinaryProfileExtension cs t, es.cost = binaryProfileScore cs t := by
  induction cs with
  | nil => exact ⟨.nil, rfl⟩
  | cons χ cs ih =>
    obtain ⟨e, he⟩ := fitch_attains (t.map χ)
    obtain ⟨es, hes⟩ := ih
    refine ⟨.cons e es, ?_⟩
    simp only [binaryProfileScore, BinaryProfileExtension.cost,
      List.map_cons, List.sum_cons] at *
    omega

/-- `lem:fitch` The sum of arbitrary binary site scores exactly tests ancestral feasibility. -/
theorem binary_profile_budget_iff (cs : List (BinaryCharacter α))
    (t : BTree (Taxon α)) (budget : Nat) :
    (∃ es : BinaryProfileExtension cs t, es.cost ≤ budget) ↔
      binaryProfileScore cs t ≤ budget := by
  constructor
  · rintro ⟨es, hes⟩
    exact Nat.le_trans (binary_profile_lower es) hes
  · intro h
    obtain ⟨es, hes⟩ := binary_profile_attains cs t
    exact ⟨es, by simpa [hes] using h⟩

theorem same_binaryProfileScore {t u : BTree (Taxon α)} (h : BTree.Same t u)
    (cs : List (BinaryCharacter α)) : binaryProfileScore cs t = binaryProfileScore cs u := by
  induction cs with
  | nil => rfl
  | cons χ cs ih =>
    have hc := (h.map χ).fitch
    simp only [binaryProfileScore, List.map_cons, List.sum_cons] at ih ⊢
    rw [hc, ih]

/-- The explicit optimizer is exact over every legal binary refinement and ancestral witness. -/
theorem unary_refinement_decision [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget := by
  simp only [BinaryOPRFeasible, binary_profile_budget_iff]
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨ρ, hρ⟩ := all_refinements vars hn ht
    have he := same_binaryProfileScore hρ cs
    have ho := optimizeProfile_correct vars hn cs h ρ
    omega
  · intro hopt
    exact ⟨tree vars (optimizeProfile vars cs), tree_refines vars _, hopt⟩

/-- Complete radius-three decision theorem with no restriction on character patterns. -/
theorem radius_three_decision [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget :=
  unary_refinement_decision vars hn cs
    (fun χ hχ => radius_three_unary vars χ (h χ hχ)) budget

end OPR
