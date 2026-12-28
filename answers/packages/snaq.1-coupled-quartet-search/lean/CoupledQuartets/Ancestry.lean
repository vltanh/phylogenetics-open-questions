module

public import CoupledQuartets.FirstHit

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v} {a : Fin v → Slot}

lemma step_le (N : Network v) (a : Fin v → Slot) (x : Fin v) : switchStep N a x ≤ x := by
  unfold switchStep
  split
  · exact le_rfl
  · exact (N.parent_lt _ (by assumption) _).le

lemma iter_le (N : Network v) (a : Fin v → Slot) (x : Fin v) (k : ℕ) :
    (switchStep N a)^[k] x ≤ x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (step_le N a _).trans ih

lemma reaches_root (N : Network v) (a : Fin v → Slot) (x : Fin v) (k : ℕ)
    (h : x.val ≤ k) : ((switchStep N a)^[k] x).val = 0 := by
  induction k generalizing x with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold switchStep
    split
    · omega
    · rename_i hn
      have := Fin.lt_def.mp (N.parent_lt _ hn (a x))
      omega

lemma ancestor_iff (N : Network v) (a : Fin v → Slot) (x y : Fin v) :
    y ∈ switchAncestors N a x ↔ ∃ k, (switchStep N a)^[k] x = y := by
  unfold switchAncestors
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k,_,e⟩
    exact ⟨k,e⟩
  · rintro ⟨k,rfl⟩
    by_cases h : k ≤ v
    · exact ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
    refine ⟨v,Finset.mem_range.mpr (Nat.lt_succ_self _),Fin.ext ?_⟩
    exact (reaches_root N a x v x.isLt.le).trans (reaches_root N a x k (by omega)).symm

lemma ancestor_le {x y : Fin v} (h : y ∈ switchAncestors N a x) : y ≤ x := by
  obtain ⟨k,rfl⟩ := (ancestor_iff _ _ _ _).mp h
  exact iter_le _ _ _ _

lemma self_ancestor (N : Network v) (a : Fin v → Slot) (x : Fin v) :
    x ∈ switchAncestors N a x := (ancestor_iff _ _ _ _).mpr ⟨0,rfl⟩

lemma ancestor_step (N : Network v) (a : Fin v → Slot) (x : Fin v) :
    switchAncestors N a x = insert x (switchAncestors N a (switchStep N a x)) := by
  ext y
  rw [Finset.mem_insert,ancestor_iff,ancestor_iff]
  constructor
  · rintro ⟨_|k,e⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨k,(Function.iterate_succ_apply _ _ _).symm.trans e⟩
  · rintro (rfl|⟨k,e⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨k+1,(Function.iterate_succ_apply _ _ _).trans e⟩

lemma ancestor_update (N : Network v) (a : Fin v → Slot) (x z : Fin v) (j : Slot)
    (h : x < z) :
    switchAncestors N (Function.update a z j) x = switchAncestors N a x := by
  have e (k : ℕ) : (switchStep N (Function.update a z j))^[k] x =
      (switchStep N a)^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      have ne := ((iter_le N a x k).trans_lt h).ne
      simp only [switchStep,Function.update_of_ne ne]
  unfold switchAncestors
  simp only [e]

def entrants (s : QuartetState v) : Finset Label :=
  Finset.univ.filter fun i => s i = latest s

lemma mem_entrants {i : Label} : i ∈ entrants s ↔ s i = latest s := by
  simp [entrants]

lemma entrants_nonempty (s : QuartetState v) : (entrants s).Nonempty := by
  obtain ⟨i,e⟩ := at_latest s
  exact ⟨i,mem_entrants.mpr e⟩

lemma outside_rank {x y : Fin v} (h : y ≠ x) :
    y ∈ switchAncestors N a x ↔ y ∈ switchAncestors N a (switchStep N a x) := by
  rw [ancestor_step N a x,Finset.mem_insert,or_iff_right h]

lemma split_update (N : Network v) (a : Fin v → Slot) (s : QuartetState v)
    (hz : (latest s).val ≠ 0) (hs : (entrants s).card ≤ 1) (j : Slot) :
    switchSplit N (Function.update a (latest s) j) s =
      switchSplit N a (advance N s (sameSlot s j)) := by
  let t := advance N s (sameSlot s j)
  let u := Function.update a (latest s) j
  have low : latest t < latest s := latest_decreases _ _ _ hz
  have outside (i : Label) (y : Fin v) (h : y ≠ latest s) :
      y ∈ switchAncestors N u (s i) ↔ y ∈ switchAncestors N a (t i) := by
    have l := (le_latest t i).trans_lt low
    rw [← ancestor_update N a _ _ j l]
    unfold t advance
    by_cases e : s i = latest s
    · simp [e,sameSlot]
      rw [outside_rank (N:=N) (a:=u) h]
      simp only [u,switchStep,ite_eq_right hz,Function.update_self]
    · rw [ite_eq_right e]
  have ranks : pairAncestorRank N u s = pairAncestorRank N a t := by
    funext p
    unfold pairAncestorRank
    congr 1
    ext y
    rw [Finset.mem_inter,Finset.mem_inter]
    by_cases h : y = latest s
    · subst y
      constructor
      · rintro ⟨h1,h2⟩
        have e := Finset.card_le_one.mp hs p.val.1
          (mem_entrants.mpr (le_antisymm (le_latest _ _) (ancestor_le h1))) p.val.2
          (mem_entrants.mpr (le_antisymm (le_latest _ _) (ancestor_le h2)))
        exact (p.property.ne e).elim
      · rintro ⟨h1,_⟩
        exact (low.not_ge ((ancestor_le h1).trans (le_latest _ _))).elim
    · rw [outside _ _ h,outside _ _ h]
  change switchSplit N u s = switchSplit N a t
  unfold switchSplit
  rw [ranks]

lemma top_pair (N : Network v) (a : Fin v → Slot) (s : QuartetState v)
    (p : Pair) (hp : entrants s = leaves p) :
    switchSplit N a s = resolution p := by
  classical
  have le (t : Pair) : pairAncestorRank N a s t ≤ (s t.val.1).val ∧
      pairAncestorRank N a s t ≤ (s t.val.2).val := by
    constructor
    · exact Finset.sup_le fun x hx => Fin.le_def.mp (ancestor_le (Finset.mem_inter.mp hx).1)
    · exact Finset.sup_le fun x hx => Fin.le_def.mp (ancestor_le (Finset.mem_inter.mp hx).2)
  have seen := (leaves_subset p (entrants s)).mp hp.ge
  have own : (latest s).val ≤ pairAncestorRank N a s p := by
    apply Finset.le_sup
    rw [Finset.mem_inter,mem_entrants.mp seen.1,mem_entrants.mp seen.2]
    exact ⟨self_ancestor _ _ _,self_ancestor _ _ _⟩
  let k := Finset.univ.sup (pairAncestorRank N a s)
  have best : (latest s).val ≤ k :=
    own.trans (Finset.le_sup (Finset.mem_univ p))
  have only (t : Pair) : pairAncestorRank N a s t = k ↔ t = p := by
    constructor
    · intro e
      have sub : leaves t ⊆ entrants s := (leaves_subset _ _).mpr
        ⟨mem_entrants.mpr (le_antisymm (le_latest _ _) (Fin.le_def.mpr
          (best.trans (e.ge.trans (le t).1)))),
         mem_entrants.mpr (le_antisymm (le_latest _ _) (Fin.le_def.mpr
          (best.trans (e.ge.trans (le t).2))))⟩
      rw [hp] at sub
      exact leaves_injective (Finset.eq_of_subset_of_card_le sub (by rw [leaves_card,leaves_card]))
    · rintro rfl
      exact le_antisymm (Finset.le_sup (Finset.mem_univ _)) (Finset.sup_le fun t _ =>
        (le t).1.trans ((Fin.le_def.mp (le_latest _ _)).trans own))
  have check (i : Resolution) :
      (∃ t, pairAncestorRank N a s t = k ∧ resolution t = i) ↔ resolution p = i := by
    simp only [only,exists_eq_left]
  unfold switchSplit
  unfold k at check
  simp only [check]
  generalize resolution p = x
  exact (by decide : ∀ r : Resolution, (if r = 0 then 0 else if r = 1 then 1 else 2) = r) x

end CoupledQuartets
