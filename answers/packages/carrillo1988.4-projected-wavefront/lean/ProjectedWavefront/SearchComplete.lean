module
public import ProjectedWavefront.QueueSound
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma complete_seed (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U D : Nat) (hDU : D ≤ U)
    (s : Nat) (x : Pos k) (B : Aln α k) (hx : (s,x) ∈ submitted d w c U s)
    (hb : valid B (suffix w x)) (budget : s + cost d B ≤ D) :
    ∃ t, t ≤ D ∧ expanded d w c U t (finish w) := by
  suffices H : ∀ n s x (B : Aln α k), D-s=n →
      (s,x) ∈ submitted d w c U s → valid B (suffix w x) → s+cost d B ≤ D →
      ∃ t, t ≤ D ∧ expanded d w c U t (finish w) by
    exact H (D-s) s x B rfl hx hb budget
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s x B hn hx hb budget
    obtain ⟨p,C,hp,hc,hbudget⟩ := promote_seed d hd w c U s D x hx B hb budget
    obtain ⟨hr,⟨A,ha,hcostA⟩,hmax⟩ := expanded_sound d hd w c U s p hp
    cases C with
    | nil =>
      have heq : p = finish w := by
        funext i
        have hi : (w i).length ≤ p i := by
          have hh := hc.2 i
          simpa [spell,suffix,List.drop_eq_nil_iff] using hh.symm
        exact Nat.le_antisymm (hr.1 i) hi
      refine ⟨s,?_,heq ▸ hp⟩
      simpa [cost] using hbudget
    | cons q C =>
      have hq := hc.1 q List.mem_cons_self
      have hpos : 0 < colCost d q := Nat.pos_of_ne_zero (fun hz =>
        hmax (zero_continuation_common d hd w c p q C hc hz))
      obtain ⟨hbound,hcol,hC⟩ := continuation_step w p hr.1 q C hc
      let t := s+colCost d q
      have ht : s < t := by dsimp [t]; omega
      have hbudget' : t+cost d C ≤ D := by
        change s+(colCost d q+cost d C) ≤ D at hbudget
        dsimp [t]
        omega
      have htD : t ≤ D := Nat.le_trans (Nat.le_add_right t _) hbudget'
      have hprefix := prefix_step w p q A C ha hc
      have hprefixcost : cost d (A++[q]) = t := by
        rw [cost_append,hcostA]
        rfl
      have hregion : region d w U (step p (mask q)) :=
        prefix_region d hd w (A++[q]) C _ hbound hprefix hC U
          (by rw [hprefixcost]; exact hbudget'.trans hDU)
      have hnew : (t,step p (mask q)) ∈ submitted d w c U (s+1) := by
        refine Or.inr ⟨p,mask q,hp,mask_nonempty q hq,hbound,?_,ht,htD.trans hDU,hregion⟩
        simp only [hcol]
        rfl
      have hnew' : (t,step p (mask q)) ∈ submitted d w c U t :=
        submitted_mono d w c U (by omega) hnew
      exact ih (D-t) (by omega) t (step p (mask q)) C rfl hnew' hC hbudget'

lemma hit_lower (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U s : Nat) (h : expanded d w c U s (finish w)) : optimum d w ≤ s := by
  obtain ⟨_,⟨A,ha,hcost⟩,_⟩ := expanded_sound d hd w c U s _ h
  have hv : valid A w := by
    convert ha using 1
    funext i
    simp [«prefix»,finish]
  exact (optimum_le d A w hv).trans_eq hcost

lemma optimal_hit (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (hU : optimum d w ≤ U) :
    expanded d w c U (optimum d w) (finish w) := by
  obtain ⟨A,ha,hcost⟩ := optimum_attained d w
  have hzero : bounded w (zero k) := fun i => Nat.zero_le _
  have hempty : valid ([] : Aln α k) («prefix» w (zero k)) :=
    ⟨by simp,fun i => by simp [spell,«prefix»,zero]⟩
  have hsuf : valid A (suffix w (zero k)) := by
    convert ha using 1
    funext i
    simp [suffix,zero]
  have hregion : region d w U (zero k) := prefix_region d hd w [] A _ hzero hempty hsuf U
    (by simpa [cost,← hcost] using hU)
  have hseed : (0,zero k) ∈ submitted d w c U 0 := ⟨rfl,hregion⟩
  obtain ⟨t,ht,hgoal⟩ := complete_seed d hd w c U (optimum d w) hU 0 (zero k) A hseed hsuf
    (by simpa using hcost.le)
  have heq := Nat.le_antisymm ht (hit_lower d hd w c U t hgoal)
  exact heq ▸ hgoal

lemma result_correct (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) :
    result d w c U = if optimum d w ≤ U then some (optimum d w) else none := by
  classical
  let hits : Set Nat := {s | s ≤ U ∧ expanded d w c U s (finish w)}
  change (if hits.Nonempty then some (sInf hits) else none) = _
  by_cases h : optimum d w ≤ U
  · have hn : hits.Nonempty := ⟨optimum d w,h,optimal_hit d hd w c U h⟩
    rw [ite_eq_left hn,ite_eq_left h]
    congr 1
    apply Nat.le_antisymm
    · exact Nat.sInf_le ⟨h,optimal_hit d hd w c U h⟩
    · exact hit_lower d hd w c U _ (Nat.sInf_mem hn).2
  · have hn : ¬ hits.Nonempty := by
      rintro ⟨s,hs,hgoal⟩
      exact h ((hit_lower d hd w c U s hgoal).trans hs)
    rw [ite_eq_right hn,ite_eq_right h]

end ProjectedWavefront
