module

public import TkfWordOverlap.Limit

public section

open scoped BigOperators
open Function

namespace TkfWordOverlap

variable {A I : Type} {h k : ℕ}

private theorem wordCount_sum [Fintype A] [DecidableEq A] (row : List A) :
    (∑ w : Fin k → A, wordCount row w) = row.length + 1 - k := by
  classical
  have window (w : Fin k → A) : wordCount row w =
      ∑ j ∈ Finset.range (row.length + 1 - k),
        if (row.drop j).take k = List.ofFn w then 1 else 0 := by
    unfold wordCount
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range, Finset.card_filter]
    simp
  simp_rw [window]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range (row.length + 1 - k), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hk : k ≤ (row.drop j).length := by
        rw [Finset.mem_range] at hj
        simp only [List.length_drop]
        omega
      have hw : ((row.drop j).take k).length = k := List.length_take.trans (Nat.min_eq_left hk)
      let w : Fin k → A := fun i => ((row.drop j).take k)[i.val]'(by omega)
      have hw' : List.ofFn w = (row.drop j).take k := by
        apply List.ext_getElem
        · simp [hw]
        · simp [w]
      simp_rw [← hw', List.ofFn_inj]
      simp
    _ = _ := by simp

private def shiftContext (a : A) (v : Fin h → A) : Fin h → A :=
  Fin.tail (Fin.snoc (α := fun _ => A) v a)

private theorem iterate_shiftContext (a : A) (v : Fin h → A)
    (n : ℕ) (i : Fin h) (hi : h ≤ (i : ℕ) + n) : (shiftContext a)^[n] v i = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Fin.snoc (α := fun _ => A) ((shiftContext a)^[n] v) a i.succ = a
    by_cases hb : (i : ℕ) + 1 < h
    · let j : Fin h := ⟨(i : ℕ) + 1, hb⟩
      have hj : j.castSucc = i.succ := Fin.ext rfl
      rw [← hj, Fin.snoc_castSucc]
      apply ih
      change h ≤ (i : ℕ) + 1 + n
      omega
    · have hj : i.succ = Fin.last h := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [hj, Fin.snoc_last]

private theorem balanced_flow_zero {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V) (g : V → ℤ) (n : ℕ) (r : V)
    (collapse : ∀ v, f^[n] v = r)
    (balance : ∀ u, g u = ∑ v, if f v = u then g v else 0)
    (total : ∑ v, g v = 0) (u : V) : g u = 0 := by
  have step (p : V → V) : (∑ v, if p v = u then g v else 0) =
      ∑ v, if p (f v) = u then g v else 0 := by
    calc
      _ = ∑ v, ∑ w, if p v = u ∧ f w = v then g w else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [balance v]
        by_cases hv : p v = u <;> simp [hv]
      _ = ∑ w, ∑ v, if p v = u ∧ f w = v then g w else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_eq_single (f w)]
        · simp
        · intro v _ hne
          simp [Ne.symm hne]
        · simp
  have iter (j : ℕ) : g u = ∑ v, if f^[j] v = u then g v else 0 := by
    induction j with
    | zero =>
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne
        simp [hne]
      · simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply]
      exact ih.trans (step (f^[j]))
  rw [iter n]
  simp only [collapse]
  by_cases hru : r = u <;> simp [hru, total]

private theorem sum_omitted [Fintype A] [DecidableEq A] (a : A)
    (g : (Fin (h + 1) → A) → ℤ) (hg : ∀ w, w (Fin.last h) ≠ a → g w = 0)
    (test : (Fin (h + 1) → A) → Prop) [DecidablePred test] :
    (∑ w, if test w then g w else 0) =
      ∑ v : Fin h → A, if test (Fin.snoc v a) then g (Fin.snoc v a) else 0 := by
  classical
  let e : A × (Fin h → A) ≃ (Fin (h + 1) → A) := Fin.snocEquiv (fun _ => A)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rfl
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro v _
    have hz : g (Fin.snoc v b) = 0 := hg _ (by simpa using hba)
    change (if test (Fin.snoc v b) then g (Fin.snoc v b) else 0) = 0
    simp [hz]
  · simp

/-- Length, retained counts and divergence determine all overlapping word counts. -/
theorem divergence_and_retained_reconstruct [Fintype A] [DecidableEq A]
    (a : A) (h : ℕ) (b c : WordBundle A I)
    (hd : ∀ i v, observedDivergence (observe (h + 1) b) i v =
      observedDivergence (observe (h + 1) c) i v)
    (heq : ∀ j, retainedCount a h b j = retainedCount a h c j) :
    observe (h + 1) b = observe (h + 1) c := by
  classical
  funext i
  have hl : (b i).length = (c i).length := heq (i, none)
  apply Prod.ext hl
  funext w
  let g (x : Fin (h + 1) → A) : ℤ := (wordCount (b i) x : ℤ) - (wordCount (c i) x : ℤ)
  have support (x : Fin (h + 1) → A) (hx : x (Fin.last h) ≠ a) : g x = 0 := by
    have e : wordCount (b i) x = wordCount (c i) x := heq (i, some ⟨x, hx⟩)
    simp [g, e]
  have total : ∑ x, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← Nat.cast_sum, wordCount_sum, hl, sub_self]
  have vertex_balance (v : Fin h → A) :
      (∑ x, if Fin.init x = v then g x else 0) =
        ∑ x, if Fin.tail x = v then g x else 0 := by
    have hv := hd i v
    simp only [observedDivergence, observe] at hv
    simp only [show ∀ (t : Prop) [Decidable t] (x y : ℤ),
        (if t then x - y else 0) = (if t then x else 0) - (if t then y else 0) by
          intro t _ x y
          by_cases ht : t <;> simp [ht], g, Finset.sum_sub_distrib]
    omega
  let f (v : Fin h → A) := g (Fin.snoc v a)
  have total' : ∑ v, f v = 0 := by
    simpa [f] using (sum_omitted a g support (fun _ => True)).symm.trans total
  have vertex_balance' (v : Fin h → A) : f v = ∑ u, if shiftContext a u = v then f u else 0 := by
    have hv := vertex_balance v
    rw [sum_omitted a g support (fun x => Fin.init x = v),
      sum_omitted a g support (fun x => Fin.tail x = v)] at hv
    calc
      f v = ∑ u : Fin h → A, if Fin.init (Fin.snoc (α := fun _ => A) u a) = v
          then g (Fin.snoc u a) else 0 := by
        simp only [Fin.init_snoc]
        rw [Finset.sum_ite_eq']
        simp [f]
      _ = ∑ u : Fin h → A, if Fin.tail (Fin.snoc (α := fun _ => A) u a) = v
          then g (Fin.snoc u a) else 0 := hv
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : shiftContext a u = v <;> simp [shiftContext, f] at hu ⊢ <;> simp [hu]
  have collapse (v : Fin h → A) : (shiftContext a)^[h] v = fun _ => a := by
    funext j
    exact iterate_shiftContext a v h j (by omega)
  have hz : g w = 0 := by
    by_cases hw : w (Fin.last h) = a
    · have hw' : Fin.snoc (Fin.init w) a = w := by
        rw [← hw, Fin.snoc_init_self]
      have hzero := balanced_flow_zero (shiftContext a) f h (fun _ => a)
        collapse vertex_balance' total' (Fin.init w)
      simpa [f, hw'] using hzero
    · exact support w hw
  change wordCount (b i) w = wordCount (c i) w
  simp only [g] at hz
  omega

end TkfWordOverlap
