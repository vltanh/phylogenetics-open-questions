module

public import RootDependence.Defs

public section

namespace RootDependence

private theorem gap_distance (u : Finset Symbol) (h : none ∉ u) :
    ¬ (u ∩ gapColumn).Nonempty := by
  rintro ⟨a, ha⟩
  have ha' := Finset.mem_inter.mp ha
  have he : a = none := by simpa [gapColumn] using ha'.2
  exact h (he ▸ ha'.1)

private theorem score_ge_gap_steps {u v : Profile} {cols : PairColumns} (h : Trace u v cols)
    (hu : gapFree u) (hv : gapFree v) (sub indel : ℕ) :
    ∃ l r : ℕ, u.length + r = v.length + l ∧
      (l + r) * indel ≤ weightedScore sub indel cols ∧ (l + r = 0 → cols = u.zip v) := by
  induction h with
  | done => exact ⟨0, 0, rfl, by simp [weightedScore], fun _ => rfl⟩
  | @left us vs cs u ht ih =>
    obtain ⟨l, r, hl, hs, hz⟩ := ih (fun c hc => hu c (by simp [hc])) hv
    have hgap := gap_distance u (hu u (by simp))
    have hcost : weightedScore sub indel ((u, gapColumn) :: cs) = indel + weightedScore sub indel cs := by
      simp [weightedScore, hgap]
    refine ⟨l+1, r, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [hcost, show l + 1 + r = (l + r) + 1 by omega, Nat.add_mul, one_mul]
      omega
    · omega
  | @right us vs cs v ht ih =>
    obtain ⟨l, r, hl, hs, hz⟩ := ih hu (fun c hc => hv c (by simp [hc]))
    have hgap : ¬ (gapColumn ∩ v).Nonempty := by
      rw [Finset.inter_comm]
      exact gap_distance v (hv v (by simp))
    have hcost : weightedScore sub indel ((gapColumn, v) :: cs) = indel + weightedScore sub indel cs := by
      simp [weightedScore, hgap]
    refine ⟨l, r+1, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [hcost, ← Nat.add_assoc, Nat.add_mul, one_mul]
      omega
    · omega
  | @both us vs cs u v ht ih =>
    obtain ⟨l, r, hl, hs, hz⟩ := ih (fun c hc => hu c (by simp [hc])) (fun c hc => hv c (by simp [hc]))
    refine ⟨l, r, ?_, ?_, fun hc => ?_⟩
    · simp only [List.length_cons]
      omega
    · exact hs.trans (by simp [weightedScore])
    · simp [hz hc]

private theorem zip_trace {u v : Profile} (he : u.length = v.length) :
    Trace u v (u.zip v) := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact .done
    | cons v vs => simp at he
  | cons u us ih =>
    cases v with
    | nil => simp at he
    | cons v vs => exact .both u v (ih (by simpa using he))

private theorem gapFree_ne_gap {u : Finset Symbol} (h : none ∉ u) : u ≠ gapColumn := by
  rintro rfl
  exact h (by simp [gapColumn])

private theorem zip_bound {u v : Profile} (hu : gapFree u) (hv : gapFree v)
    (sub indel : ℕ) :
    weightedScore sub indel (u.zip v) ≤ u.length * sub := by
  induction u generalizing v with
  | nil => simp [weightedScore]
  | cons u us ih =>
    cases v with
    | nil => simp [weightedScore]
    | cons v vs =>
      have hua := gapFree_ne_gap (hu u (by simp))
      have hva := gapFree_ne_gap (hv v (by simp))
      have ht := ih (v := vs) (fun c hc => hu c (by simp [hc])) (fun c hc => hv c (by simp [hc]))
      simp only [List.zip_cons_cons, weightedScore, List.map_cons, List.sum_cons,
        hua, hva, or_self, ite_false, List.length_cons, Nat.add_mul, one_mul] at *
      split <;> omega

private theorem zip_median_gapFree {u v : Profile} (hu : gapFree u) (hv : gapFree v) :
    gapFree (traceMedian (u.zip v)) := by
  intro c hc
  have hcm := (List.mem_filter.mp hc).1
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hcm
  have ha := hu a (List.of_mem_zip hab).1
  have hb := hv b (List.of_mem_zip hab).2
  unfold columnMerge
  split <;> simp [ha, hb]

theorem strict_gap_forces_diagonal (u v : Profile) (length sub indel : ℕ)
    (hu : u.length = length) (hv : v.length = length)
    (hu0 : gapFree u) (hv0 : gapFree v) (_hu1 : validProfile u) (_hv1 : validProfile v)
    (h : length * sub < 2 * indel) (cols : PairColumns)
    (hc : Trace u v cols)
    (hopt : ∀ other, Trace u v other → weightedScore sub indel cols ≤ weightedScore sub indel other) :
    cols = u.zip v ∧ gapFree (traceMedian cols) := by
  obtain ⟨l, r, hl, hlow, hz⟩ := score_ge_gap_steps hc hu0 hv0 sub indel
  have hzip := zip_trace (hu.trans hv.symm)
  have hbound := (hopt (u.zip v) hzip).trans (zip_bound hu0 hv0 sub indel)
  have hzero : l + r = 0 := by
    by_contra hn
    have htwo : 2 ≤ l + r := by omega
    have hbad := (Nat.mul_le_mul_right indel htwo).trans (hlow.trans hbound)
    rw [hu] at hbad
    omega
  rw [hz hzero]
  exact ⟨rfl, zip_median_gapFree hu0 hv0⟩

end RootDependence
