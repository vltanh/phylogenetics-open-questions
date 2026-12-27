module
public import AlignmentMargins.Agreement
public import AlignmentMargins.SpineCorr
public import AlignmentMargins.Regular

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open Spine Block

/-- `thm:failure` Equal homology counts with disjoint limiting tree topologies. -/
lemma equal_scores_disjoint_limits (n q : ℕ) (hn : 4 ≤ n) (hq : 2 ≤ q)
    (alpha : ℝ) (ha : 0 < alpha) :
    ∃ M M' : Model n, (∀ A, internalSplit M A → ¬ internalSplit M' A) ∧
      ∃ alg₁ alg₂ : (m : ℕ) → (Fin n → Fin (2*m) → Fin q) → Table (Fin n) (2*m),
        ∀ stream : ℕ → Fin n → Fin q, regular M stream →
          (∀ᶠ m : ℕ in atTop,
            let rows := toRows stream (2*m)
            let A := alg₁ m rows
            let B := alg₂ m rows
            validTable A ∧ validTable B ∧ scoresEqual A B ∧
            1 - alpha < (tcCount A : ℝ) / (2*m : ℕ) ∧
            1 - alpha <
              (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
                (matching A i j ∩ matching (gapless (2*m)) i j).card) /
              ((n * (n - 1) * (2*m) : ℕ) : ℝ)) ∧
          ∀ i j : Fin n, i ≠ j →
            Tendsto (fun m => pairedScore (toRows stream (2*m))
              (alg₁ m (toRows stream (2*m))) i j) atTop (nhds (corr M i j)) ∧
            Tendsto (fun m => pairedScore (toRows stream (2*m))
              (alg₂ m (toRows stream (2*m))) i j) atTop (nhds (corr M' i j)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let b : ℝ := 1/(q:ℝ) * (1/(2*q:ℝ))^(n+1-2+(n+1))
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ν,hν,hν'⟩ := exists_between (show 0 < min alpha (min 1 (b*b)) by positivity)
  obtain ⟨hα,hν1,hνb⟩ := (show ν < alpha ∧ ν < 1 ∧ ν < b*b by
    simpa only [lt_min_iff] using hν')
  let t := ν/(4*q:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < (4*q:ℝ))]
    linarith
  let M := tree hn (Equiv.refl _) t ht ht'
  let T := tree hn (rev _) t ht ht'
  have hM (i : Fin n) : 0 < corr M 0 i.succ ∧ corr M 0 i.succ ≤ t :=
    focal_small 0 _ rfl (Fin.succ_ne_zero i)
  have hT (i : Fin n) : 0 < corr T 0 i.succ ∧ corr T 0 i.succ ≤ t :=
    focal_small 0 _ (by simp [rev_value]) (Fin.succ_ne_zero i)
  have hs (i j : Fin n) (h : i.succ ≠ j.succ) : corr M i.succ j.succ = corr T i.succ j.succ :=
    same_backbone (by simp) (by simp) h
  obtain ⟨p⟩ := build_plan hq hν hν1 hM hM (fun _ _ _ => rfl)
  obtain ⟨r⟩ := build_plan hq hν hν1 hM hT hs
  have hl (x : Fin (n+1) → Fin q) : b ≤ siteMass M x :=
    model_lower hq M (fun v => half v) x
  have hp (x y : Fin (n+1) → Fin q) : ν < siteMass M x * siteMass M y :=
    hνb.trans_le (mul_le_mul (hl x) (hl y) hb.le (model_nonneg hq M _))
  let A : Fin q := ⟨0,by omega⟩
  let B : Fin q := ⟨1,by omega⟩
  have hAB : A ≠ B := by simp [A,B]
  refine ⟨M,T,fun _ => disjoint_splits _,align A B p.w ν,align A B r.w ν,
    fun stream hr => ⟨?_,?_⟩⟩
  · filter_upwards [enough (A := A) (B := B) hr hν.le hp p.pos p.total,
      enough (A := A) (B := B) hr hν.le hp r.pos r.total,eventually_gt_atTop 0]
        with m hm hm' hpos
    have hp' := (chosen_card hAB hm).trans (quota_sum p.pos p.total hν.le m)
    have hr' := (chosen_card hAB hm').trans (quota_sum r.pos r.total hν.le m)
    exact agreement hn hpos hν hα hp' hr' 0 ⟨1,by omega⟩ (by simp)
  · intro i j hij
    exact ⟨all_limits hq hν hν1 p hr hAB hp i j hij,all_limits hq hν hν1 r hr hAB hp i j hij⟩

end AlignmentMarginsProof
