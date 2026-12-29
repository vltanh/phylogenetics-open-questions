module

public import OPR.ApproxDefs
public import OPR.Claims

@[expose] public section

namespace OPR

variable {α : Type}

private theorem compare_attached (t : BTree α) (χ ψ : α → Bool)
    (p : Bool) (e : Extension (t.map ψ)) :
    (fitch (t.map χ)).1 + miss (fitch (t.map χ)).2 p ≤
      e.cost + change p e.root + discrepancy t χ ψ := by
  induction t generalizing p with
  | leaf x =>
    cases e
    simp only [Extension.root, Extension.cost]
    cases p <;> cases hc : χ x <;> cases hd : ψ x <;>
      simp [BTree.map, discrepancy, BTree.leaves,
        fitch, change, miss, hc, hd]
  | fork l r ihl ihr =>
    cases e with
    | fork b el er =>
      have hl := ihl b el
      have hr := ihr b er
      obtain ⟨ul, hul⟩ := fitch_attached_attains (l.map χ) b
      obtain ⟨ur, hur⟩ := fitch_attached_attains (r.map χ) b
      have h := fitch_attached_lower (.fork b ul ur) p
      refine h.trans ?_
      simp only [Extension.cost, Extension.root, discrepancy, BTree.leaves,
        List.filter_append, List.length_append] at hl hr hul hur ⊢
      omega

/-- `lem:stability` Altering a leaf observation costs at most one additional change. -/
theorem score_lipschitz (t : BTree α) (χ ψ : α → Bool) :
    (fitch (t.map χ)).1 ≤ (fitch (t.map ψ)).1 + discrepancy t χ ψ := by
  obtain ⟨e,he⟩ := fitch_attains (t.map ψ)
  have hl := compare_attached t χ ψ e.root e
  simp only [he, change, ↓reduceIte] at hl
  omega

private theorem perm_comb (vars : List α) (ρ : α → Mode) :
    (comb vars ρ).leaves.Perm (skeletonComb vars).leaves := by
  induction vars with
  | nil => exact .refl _
  | cons v vs ih =>
    let p := (cherry v false).leaves
    let q := (cherry v true).leaves
    have hp : (p ++ q ++ (comb vs ρ).leaves).Perm (p ++ q ++ (skeletonComb vs).leaves) :=
      ih.append_left (p ++ q)
    have hq := (List.perm_append_comm (l₁ := q) (l₂ := p)).append ih
    cases hm : ρ v with
    | positive =>
      rw [comb, hm]
      change (p ++ (q ++ (comb vs ρ).leaves)).Perm _
      rw [← List.append_assoc]
      exact hp
    | negative =>
      rw [comb, hm]
      change (q ++ (p ++ (comb vs ρ).leaves)).Perm _
      rw [← List.append_assoc]
      exact hq
    | neutral => rw [comb, hm]; exact hp

/-- `lem:ports` The representative retains exactly the input taxa. -/
theorem resolution_leaves (vars : List α) (ρ : α → Mode) :
    (tree vars ρ).leaves.Perm (skeleton vars).leaves :=
  (perm_comb vars ρ).append_left [Taxon.left]

private theorem background_score (vars : List α) (ρ : α → Mode) :
    siteScore vars background ρ = 2 * vars.length + 1 := by
  let c : Clause α := fun _ => none
  have hs : satisfies vars c ρ = false := by simp [satisfies, c]
  have hc : clauseSize vars c = 0 := by simp [clauseSize, c]
  change (fitch ((tree vars ρ).map (character c))).1 = _
  rw [tree_fitch_score, baseCost_formula, hs, hc]
  simp

/-- `lem:stability` Every site score lies within its Hamming distance of the reference score. -/
theorem one_site_bounds (vars : List α) (ρ : α → Mode) (χ : BinaryCharacter α) :
    siteScore vars χ ρ ≤ 2 * vars.length + 1 + siteDistance vars χ ∧
    2 * vars.length + 1 ≤ siteScore vars χ ρ + siteDistance vars χ := by
  have ht := resolution_leaves vars ρ
  have he : discrepancy (tree vars ρ) χ background = siteDistance vars χ :=
    (ht.filter (fun x => χ x != background x)).length_eq
  have hd : discrepancy (tree vars ρ) background χ = siteDistance vars χ := by
    rw [← he]
    unfold discrepancy
    congr 1
    apply List.filter_congr
    intro x _
    cases χ x <;> cases background x <;> rfl
  have hb := background_score vars ρ
  rw [← hb, ← he]
  refine ⟨score_lipschitz _ _ _, ?_⟩
  rw [he, ← hd]
  exact score_lipschitz _ _ _

/-- `lem:stability` Summed Hamming distance bounds deviation from the reference total. -/
theorem aggregate_bounds (vars : List α) (ρ : α → Mode) (cs : List (BinaryCharacter α)) :
    binaryProfileScore cs (tree vars ρ) ≤
      cs.length * (2 * vars.length + 1) + totalDistance vars cs ∧
    cs.length * (2 * vars.length + 1) ≤
      binaryProfileScore cs (tree vars ρ) + totalDistance vars cs := by
  induction cs with
  | nil => simp [binaryProfileScore, totalDistance]
  | cons χ cs ih =>
    have ht := one_site_bounds vars ρ χ
    simp only [totalDistance, binaryProfileScore, siteScore, List.map_cons, List.sum_cons,
      List.length_cons, Nat.succ_mul] at ht ih ⊢
    omega

/-- `lem:stability` A uniform radius controls the summed distance. -/
theorem aggregate_radius (vars : List α) (cs : List (BinaryCharacter α)) (r : Nat)
    (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r) : totalDistance vars cs ≤ cs.length * r := by
  induction cs with
  | nil => simp [totalDistance]
  | cons χ cs ih =>
    have hi := ih (fun ψ hψ => h ψ (by simp [hψ]))
    have ht := h χ (by simp)
    simp only [totalDistance, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hi ⊢
    omega

/-- `lem:stability` A small summed distance guarantees a multiplicative bound between any resolutions. -/
theorem ratio_bound (vars : List α) (ρ σ : α → Mode) (cs : List (BinaryCharacter α))
    (q : Nat) (h : (2 * q + 1) * totalDistance vars cs ≤ cs.length * (2 * vars.length + 1)) :
    q * binaryProfileScore cs (tree vars ρ) ≤ (q + 1) * binaryProfileScore cs (tree vars σ) := by
  have hu := (aggregate_bounds vars ρ cs).1
  have hl := (aggregate_bounds vars σ cs).2
  have hh := Nat.mul_le_mul_left q (show binaryProfileScore cs (tree vars ρ) ≤
      binaryProfileScore cs (tree vars σ) + 2 * totalDistance vars cs by omega)
  rw [Nat.mul_add, Nat.mul_left_comm q 2] at hh
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

end OPR
