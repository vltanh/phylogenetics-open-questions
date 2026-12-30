module

public import AnchoredCycle.Gain
public import AnchoredCycle.NormalForm

@[expose] public section

namespace AnchoredCycle.Opt

open Finset
variable {α : Type*} {F : Finset (Triple α)} {U : Finset α}

theorem best_spec {A : List (List α × ℚ)} (ha : A ≠ []) :
    best A ∈ A ∧ ∀ p ∈ A, p.2 ≤ (best A).2 := by
  induction A with
  | nil => contradiction
  | cons p l ih =>
    by_cases he : l = []
    · subst l
      simp [best]
    obtain ⟨hm,hh⟩ := ih he
    rw [best]
    simp only [List.isEmpty_iff, he, Bool.or_eq_true, decide_eq_true_eq, false_or]
    split
    · rename_i h
      refine ⟨List.mem_cons_self, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hh _ hy).trans h
    · rename_i h
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_of_not_ge h
      · exact hh _ hy

variable [DecidableEq α]

theorem perm_end {l : List α} {v : α} :
    Permutes U (l ++ [v]) ↔ v ∈ U ∧ v ∉ l ∧ Permutes (U.erase v) l := by
  simp only [Permutes,List.nodup_append_comm (l₁ := l) (l₂ := [v]),List.singleton_append,
    List.nodup_cons,List.toFinset_append,List.toFinset_cons,List.toFinset_nil]
  constructor
  · rintro ⟨⟨hv,hn⟩,rfl⟩
    exact ⟨by simp,hv,hn,by ext a; by_cases h : a = v <;> simp [h,hv]⟩
  · rintro ⟨hv,hn,hl,he⟩
    exact ⟨⟨hn,hl⟩,by rw [he,union_comm]; simp [hv]⟩

/-- `thm:dp` The recurrence returns a maximizing prefix and score. -/
theorem solve_optimal (hF : Proper F) (w : Triple α → ℚ)
    (order : List α) (m : ℕ) (hU : U.card = m) (hl : ∀ v ∈ U, v ∈ order) :
    Optimal F w U (solve F w order m U) := by
  induction m generalizing U with
  | zero =>
    rw [card_eq_zero] at hU
    subst U
    have he : credit F w [] = 0 := by simp [credit,paid,Past]
    refine ⟨by simp [Permutes,solve],he.symm,?_⟩
    intro l hn
    have h : l = [] := by simpa using hn.2
    rw [h,he]
    exact le_rfl
  | succ m ih =>
    let A := (order.filter fun v => v ∈ U).map fun v =>
      extend F w U (solve F w order m (U.erase v)) v
    have step (v : α) (hv : v ∈ U) : Optimal F w (U.erase v) (solve F w order m (U.erase v)) :=
      ih (by rw [card_erase_of_mem hv,hU]; simp) (fun x hx => hl x (mem_erase.mp hx).2)
    have member (v : α) (hv : v ∈ U) :
        extend F w U (solve F w order m (U.erase v)) v ∈ A :=
      List.mem_map.mpr ⟨v, by simp [hv,hl v hv],rfl⟩
    have hn : A ≠ [] := by
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
      have hh := member v hv
      exact fun e => by rw [e] at hh; simp at hh
    obtain ⟨hm,hmax⟩ := best_spec hn
    change Optimal F w U (best A)
    refine ⟨?_,?_,?_⟩
    · obtain ⟨v,hv,h⟩ := List.mem_map.mp hm
      have hh : v ∈ U := by simpa using (List.mem_filter.mp hv).2
      have he := (step v hh).1
      rw [← h]
      exact perm_end.mpr ⟨hh,by rw [← List.mem_toFinset,he.2]; simp,he⟩
    · obtain ⟨v,hv,h⟩ := List.mem_map.mp hm
      have hh : v ∈ U := by simpa using (List.mem_filter.mp hv).2
      have he := step v hh
      have hx : v ∉ (solve F w order m (U.erase v)).1 := by
        rw [← List.mem_toFinset,he.1.2]
        simp
      rw [← h]
      simp only [extend,credit_append hF w hx,he.1.2,he.2.1]
    · intro l hp
      have hne : l ≠ [] := by intro h; have hh := hp.2; rw [h] at hh; simp [← hh] at hU
      obtain ⟨p,v,rfl⟩ : ∃ p v, l = p ++ [v] := ⟨l.dropLast,l.getLast hne,
        (List.dropLast_append_getLast hne).symm⟩
      obtain ⟨hv,hn,hp⟩ := perm_end.mp hp
      apply le_trans _ (hmax _ (member v hv))
      rw [credit_append hF w hn,hp.2]
      exact add_le_add_left ((step v hv).2.2 p hp) _

/-- `thm:dp` At the full set the returned single cycle maximizes the network score. -/
theorem network_optimum (hF : Proper F) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (order : List α) (hU : 3 ≤ U.card)
    (hl : ∀ v ∈ U, v ∈ order) (ht : ∀ t ∈ F, t.left ∈ U ∧ t.right ∈ U) :
    let p := solve F w order U.card U
    On U (singleCycle p.1) ∧ networkScore F w (singleCycle p.1) = p.2 ∧
    ∀ n, On U n → networkScore F w n ≤ p.2 := by
  have he (l : List α) (h : Permutes U l) : credit F w l = orderScore F w l := by
    apply credit_full
    intro t hh
    simpa [← h.2] using ht t hh
  have hp := solve_optimal hF w order _ rfl hl
  refine ⟨singleCycle_on hp.1.1 hp.1.2 hU,?_,?_⟩
  · rw [singleCycle_score, ← he _ hp.1, hp.2.1]
  · intro n hn
    apply le_trans (networkScore_le_frontier F w hw n)
    rw [← he _ hn.2]
    exact hp.2.2 _ hn.2

/-- `thm:dp` For positive weights full score is equivalent to compatibility. -/
theorem decision (hF : Proper F) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 < w t) (order : List α) (hU : 3 ≤ U.card)
    (hl : ∀ v ∈ U, v ∈ order) (ht : ∀ t ∈ F, t.left ∈ U ∧ t.right ∈ U) :
    (solve F w order U.card U).2 = ∑ t ∈ F, w t ↔
      ∃ n, On U n ∧ ∀ t ∈ F, Displays n t := by
  classical
  have he := network_optimum hF w (fun t h => (hw t h).le) order hU hl ht
  have hm (n : Cactus α) (t) (h : t ∈ F) :
      (if Displays n t then w t else 0) ≤ w t := by
    split
    · exact le_rfl
    exact (hw _ h).le
  constructor
  · intro ho
    refine ⟨_, he.1, ?_⟩
    have h := he.2.1.trans ho
    have hz := (sum_eq_sum_iff_of_le (hm _)).mp h
    intro t h'
    by_contra hn
    have hh := hz t h'
    simp [hn] at hh
    exact (hw t h').ne hh
  · rintro ⟨n, hn, h⟩
    rw [← he.2.1]
    apply le_antisymm (sum_le_sum (hm _))
    have hh := he.2.2 n hn
    rw [← he.2.1] at hh
    have hn' : networkScore F w n = ∑ t ∈ F, w t :=
      sum_congr rfl (fun t ht => ite_eq_left (h t ht))
    exact hn'.ge.trans hh

end AnchoredCycle.Opt
