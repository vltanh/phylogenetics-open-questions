module
public import ProjectedWavefront.PairBounds
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma prepend_cancel (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (u v : List α) (a : α) : pairOpt d (a::u) (a::v) = pairOpt d u v := by
  apply Nat.le_antisymm
  · obtain ⟨A,ha,hcost⟩ := pairOpt_attained d u v
    let q : Col α 2 := fun _ => some a
    have hv : valid (q::A) ![a::u,a::v] := by
      refine ⟨?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨0,rfl⟩
        · exact ha.1 z hz
      · intro i
        fin_cases i <;> simp only [spell_cons,q] <;> rw [ha.2] <;> rfl
    have hp := pairOpt_le d (q::A) _ _ hv
    simpa [pairSum,q,hd (some a),← hcost] using hp
  · obtain ⟨A,ha,hcost⟩ := pairOpt_attained d (a::u) (a::v)
    have hv : valid (clipped (fun _ => 1) A) ![u,v] := by
      convert valid_clipped A ![a::u,a::v] ha (fun _ => 1) using 1
      funext i
      fin_cases i <;> simp
    have hL : ∀ z, d (some z) none = d (some a) none := fun z => hc.1 z a
    have hR : ∀ z, d none (some z) = d none (some a) := fun z => hc.2 z a
    have hclip : pairSum d (clipped (fun _ => 1) A) 0 1 ≤ pairSum d A 0 1 := by
      simpa [natCredit] using pair_clip_credit d _ _ hd hL hR A (fun _ => 1) 0 1
    exact (pairOpt_le d _ _ _ hv).trans (hclip.trans_eq hcost)

lemma cancel_common (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (u v : List α) (a : α) :
    pairOpt d (a::u) (a::v) = pairOpt d u v ∧
    pairOpt d (u++[a]) (v++[a]) = pairOpt d u v := by
  refine ⟨prepend_cancel d hd hc u v a,?_⟩
  rw [← pairOpt_reverse d (u++[a]) (v++[a])]
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
  rw [prepend_cancel d hd hc,pairOpt_reverse]

lemma common_pair_scores (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (w : Words α k) (c : Fin k) (x : Pos k) (r : Nat) (run : common w c x r)
    (i j : Fin k) :
    pairOpt d («prefix» w (shift x r) i) («prefix» w (shift x r) j) =
      pairOpt d («prefix» w x i) («prefix» w x j) ∧
    pairOpt d (suffix w (shift x r) i) (suffix w (shift x r) j) =
      pairOpt d (suffix w x i) (suffix w x j) := by
  induction r with
  | zero =>
    have hz : shift x 0 = x := by funext t; exact Nat.add_zero (x t)
    rw [hz]
    exact ⟨rfl,rfl⟩
  | succ r ih =>
    have hr : common w c x r := by
      refine ⟨?_,fun l hl t => run.2 l (by omega) t⟩
      intro t
      have ht := run.1 t
      simp only [shift] at *
      omega
    obtain ⟨hp,hs⟩ := ih hr
    have hlen (t : Fin k) : x t+r < (w t).length := by
      have ht := run.1 t
      simp only [shift] at ht
      omega
    let a := (w c)[x c+r]'(hlen c)
    have hget (t : Fin k) : (w t)[x t+r]'(hlen t) = a := by
      have ht := run.2 r (by omega) t
      simpa only [List.getElem?_eq_getElem (hlen t),List.getElem?_eq_getElem (hlen c),Option.some.injEq] using ht
    have hpre (t : Fin k) : «prefix» w (shift x (r+1)) t =
        «prefix» w (shift x r) t ++ [a] := by
      simpa [«prefix»,shift,Nat.add_assoc,hget t] using List.take_succ_eq_append_getElem (hlen t)
    have hsuf (t : Fin k) : suffix w (shift x r) t =
        a :: suffix w (shift x (r+1)) t := by
      simpa [suffix,shift,Nat.add_assoc,hget t] using List.drop_eq_getElem_cons (hlen t)
    constructor
    · rw [hpre i,hpre j,(cancel_common d hd hc _ _ a).2]
      exact hp
    · rw [hsuf i,hsuf j,(cancel_common d hd hc _ _ a).1] at hs
      exact hs

lemma free_region (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (x : Pos k) (r : Nat)
    (hx : region d w U x) (run : common w c x r) : region d w U (shift x r) := by
  refine ⟨run.1,?_⟩
  intro i j hij
  have hd' : zeroDiag (d i j) := fun z => ((hd i j hij).2 z z).2 rfl
  obtain ⟨hp,hs⟩ := common_pair_scores (d i j) hd' (hd i j hij).1 w c x r run i j
  rw [hp,hs]
  exact hx.2 i j hij


end ProjectedWavefront
