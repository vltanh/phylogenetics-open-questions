import IndelACS.Defs

namespace IndelACS

variable {α : Type*} [DecidableEq α]

theorem source_append (p q : List (Column α)) : source (p ++ q) = source p ++ source q := by
  induction p with
  | nil => rfl
  | cons c p ih => cases c <;> simp [source, ih]

theorem target_append (p q : List (Column α)) : target (p ++ q) = target p ++ target q := by
  induction p with
  | nil => rfl
  | cons c p ih => cases c <;> simp [target, ih]

theorem cost_append (p q : List (Column α)) : editCost (p ++ q) = editCost p + editCost q := by
  induction p with
  | nil => simp [editCost]
  | cons c p ih => cases c <;> simp [editCost, ih, Nat.add_assoc]

theorem identity_script (x : List α) :
    source (x.map (fun a => Column.pair a a)) = x ∧
    target (x.map (fun a => Column.pair a a)) = x ∧
    editCost (x.map (fun a => Column.pair a a)) = 0 := by
  induction x with
  | nil => simp [source, target, editCost]
  | cons a x ih => simpa [source, target, editCost] using ih

theorem edit_refl (x : List α) : EditWithin 0 x x := by
  obtain ⟨hs, ht, hc⟩ := identity_script x
  exact ⟨x.map (fun a => Column.pair a a), hs, ht, hc.le⟩

theorem edit_mono {e f : ℕ} {x y : List α} (h : EditWithin e x y) (hef : e ≤ f) :
    EditWithin f x y := by
  obtain ⟨s, hs, ht, hc⟩ := h
  exact ⟨s, hs, ht, hc.trans hef⟩

theorem edit_append {e f : ℕ} {x y u v : List α}
    (hx : EditWithin e x y) (hu : EditWithin f u v) :
    EditWithin (e + f) (x ++ u) (y ++ v) := by
  obtain ⟨p, hp, hq, hc⟩ := hx
  obtain ⟨q, hr, hs, hd⟩ := hu
  refine ⟨p ++ q, ?_, ?_, ?_⟩
  · simp [source_append, hp, hr]
  · simp [target_append, hq, hs]
  · rw [cost_append]; omega

theorem deletion_script (x : List α) :
    source (x.map Column.delete) = x ∧ target (x.map Column.delete) = [] ∧
      editCost (x.map Column.delete) = x.length := by
  induction x with
  | nil => simp [source, target, editCost]
  | cons a x ih => simpa [source, target, editCost, Nat.add_comm] using ih

theorem delete_all (x : List α) : EditWithin x.length x [] := by
  obtain ⟨hs, ht, hc⟩ := deletion_script x
  exact ⟨x.map Column.delete, hs, ht, hc.le⟩

theorem pair_zip_script (x y : List α) (hlen : x.length = y.length) :
    source ((x.zip y).map (fun p => Column.pair p.1 p.2)) = x ∧
    target ((x.zip y).map (fun p => Column.pair p.1 p.2)) = y ∧
    editCost ((x.zip y).map (fun p => Column.pair p.1 p.2)) = mismatchCost x y := by
  induction x generalizing y with
  | nil =>
      have hy : y = [] := List.length_eq_zero.mp (by simpa using hlen.symm)
      subst y
      simp [source, target, editCost, mismatchCost]
  | cons a x ih =>
      cases y with
      | nil => simp at hlen
      | cons b y =>
          have htail : x.length = y.length := by simpa using hlen
          obtain ⟨hs, ht, hc⟩ := ih y htail
          simp [source, target, editCost, mismatchCost, hs, ht, hc]

theorem mismatch_is_edit {x y : List α} {k : ℕ} (h : MismatchWithin k x y) :
    EditWithin k x y := by
  obtain ⟨hs, ht, hc⟩ := pair_zip_script x y h.1
  refine ⟨(x.zip y).map (fun p => Column.pair p.1 p.2), hs, ht, ?_⟩
  rw [hc]
  exact h.2

/-- Every source coordinate cuts an actual transcript, even when target
coordinates differ and insertions occur at the cut. -/
theorem cut_script (s : List (Column α)) (n : ℕ) (hn : n ≤ (source s).length) :
    ∃ p q, s = p ++ q ∧ (source p).length = n := by
  induction s generalizing n with
  | nil =>
      have h : n = 0 := by simpa [source] using hn
      subst n
      exact ⟨[], [], rfl, rfl⟩
  | cons c s ih =>
      by_cases hz : n = 0
      · subst n; exact ⟨[], c :: s, rfl, rfl⟩
      cases c with
      | pair a b =>
          have h : n - 1 ≤ (source s).length := by simp [source] at hn; omega
          obtain ⟨p, q, heq, hlen⟩ := ih (n - 1) h
          refine ⟨Column.pair a b :: p, q, by simp [heq], ?_⟩
          simp [source, hlen]; omega
      | delete a =>
          have h : n - 1 ≤ (source s).length := by simp [source] at hn; omega
          obtain ⟨p, q, heq, hlen⟩ := ih (n - 1) h
          refine ⟨Column.delete a :: p, q, by simp [heq], ?_⟩
          simp [source, hlen]; omega
      | insert b =>
          obtain ⟨p, q, heq, hlen⟩ := ih n (by simpa [source] using hn)
          exact ⟨Column.insert b :: p, q, by simp [heq], hlen⟩

theorem source_length_bound (s : List (Column α)) :
    (source s).length ≤ (target s).length + editCost s := by
  induction s with
  | nil => simp [source, target, editCost]
  | cons c s ih =>
      cases c with
      | pair a b => simp [source, target, editCost]; omega
      | delete a => simp [source, target, editCost]; omega
      | insert b => simp [source, target, editCost]; omega

theorem edit_length_bound {x y : List α} {k : ℕ} (h : EditWithin k x y) :
    x.length ≤ y.length + k := by
  obtain ⟨s, hs, ht, hc⟩ := h
  have hlen := source_length_bound s
  rw [hs, ht] at hlen
  omega

/-- A source subinterval inherits an actual target substring and an edit
transcript of no greater cost. This justifies the endpoint sweep under indels. -/
theorem realizable_restrict {x y : List α} {k first last i j : ℕ}
    (h : Realizable x y k first last)
    (hli : first ≤ i) (hij : i ≤ j) (hjr : j ≤ last) : Realizable x y k i j := by
  obtain ⟨sx, sy, ⟨px, qx, hx, hpx, hlast⟩, ⟨py, qy, hy⟩,
    script, hsource, htarget, hcost⟩ := h
  have hcut : i - first ≤ (source script).length := by rw [hsource]; omega
  obtain ⟨p, rest, hscript, hplen⟩ := cut_script script (i - first) hcut
  have htotal : (source p).length + (source rest).length = sx.length := by
    simpa [hscript, source_append] using congrArg List.length hsource
  have hcut' : j - i ≤ (source rest).length := by omega
  obtain ⟨middle, q, hrest, hmiddle⟩ := cut_script rest (j - i) hcut'
  have hsx : sx = source p ++ source middle ++ source q := by
    rw [hscript, hrest, source_append, source_append] at hsource
    simpa [List.append_assoc] using hsource.symm
  have hsy : sy = target p ++ target middle ++ target q := by
    rw [hscript, hrest, target_append, target_append] at htarget
    simpa [List.append_assoc] using htarget.symm
  refine ⟨source middle, target middle,
    ⟨px ++ source p, source q ++ qx, ?_, ?_, ?_⟩,
    ⟨py ++ target p, target q ++ qy, ?_⟩, middle, rfl, rfl, ?_⟩
  · simp [hx, hsx, List.append_assoc]
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp [hy, hsy, List.append_assoc]
  · rw [hscript, hrest, cost_append, cost_append] at hcost
    omega

theorem realizable_length_bound {x y : List α} {k first last : ℕ}
    (h : Realizable x y k first last) : last - first ≤ y.length + k := by
  obtain ⟨sx, sy, ⟨px, qx, hx, hpx, hlast⟩, ⟨py, qy, hy⟩, he⟩ := h
  have hlen := edit_length_bound he
  have hsy : sy.length ≤ y.length := by
    rw [hy]
    simp only [List.length_append]
    omega
  omega

end IndelACS
