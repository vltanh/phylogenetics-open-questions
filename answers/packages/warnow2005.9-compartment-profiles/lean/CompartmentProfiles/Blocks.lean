module
public import CompartmentProfiles.BlockDefs
public import CompartmentProfiles.Metric

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

def singleBlock {k : ℕ} (a : Association k) (i : Fin k) :=
  rootedTriple (blockCherry i 0) (blockCherry i 1) (blockCherry i 2) (a i)

lemma active_cherry {k : ℕ} (i : Fin k) (s t : Fin 3) (p : Bool) :
    unitMessage (privateColumn (i,s)) (blockCherry i t) p = unitChange p (decide (s=t)) := by
  cases p <;> by_cases h : s = t <;> simp [unitMessage,blockCherry,unitChange,privateColumn,h]

lemma neutral_cherry {k : ℕ} (j : BlockSite k) (i : Fin k) (h : j.1 ≠ i) (t : Fin 3) (p : Bool) :
    unitMessage (privateColumn j) (blockCherry i t) p = 1 := by
  cases p <;> simp [unitMessage,blockCherry,unitChange,privateColumn,h]

lemma active_block {k : ℕ} (a : Association k) (i : Fin k) (s : Fin 3) (p : Bool) :
    unitMessage (privateColumn (i,s)) (singleBlock a i) p =
      1 + if p = true ∧ s ≠ a i then 1 else 0 := by
  unfold singleBlock
  generalize a i = t
  fin_cases t <;> simp [rootedTriple]
  all_goals
    simp only [unitMessage,active_cherry]
    fin_cases s <;> cases p <;> decide

lemma neutral_block {k : ℕ} (a : Association k) (j : BlockSite k) (i : Fin k)
    (h : j.1 ≠ i) (p : Bool) : unitMessage (privateColumn j) (singleBlock a i) p = 3 := by
  unfold singleBlock rootedTriple
  split_ifs <;> cases p <;> simp [unitMessage,neutral_cherry j i h,unitChange]

lemma block_list {k : ℕ} (a : Association k) (j : BlockSite k)
    (l : List (Fin k)) (hn : l.Nodup) :
    match joinBlocks (l.map (singleBlock a)) with
    | none => l = []
    | some T => ∀ p, unitMessage (privateColumn j) T p =
        if j.1 ∈ l then 3*(l.length-1) + 1 + if p = true ∧ j.2 ≠ a j.1 then 1 else 0
        else 3*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    specialize ih hn
    simp only [List.map_cons,joinBlocks]
    cases h : joinBlocks (l.map (singleBlock a)) with
    | none =>
      rw [h] at ih
      have he : l = [] := ih
      subst l
      intro p
      by_cases hx : j.1 = i
      · subst i; simpa using active_block a j.1 j.2 p
      · simpa [hx] using neutral_block a j i hx p
    | some T =>
      rw [h] at ih
      have hl : 0 < l.length := List.length_pos_iff.mpr (by intro e; simp [e,joinBlocks] at h)
      intro p
      change unitMessage (privateColumn j) (fork (singleBlock a i) T) p = _
      simp only [unitMessage,ih,List.length_cons,List.mem_cons]
      by_cases hx : j.1 = i
      · subst i
        rw [active_block a j.1 j.2 false,active_block a j.1 j.2 true]
        cases p <;> by_cases he : j.2 = a j.1 <;> simp [he,unitChange,hi] <;> omega
      · simp only [neutral_block a j i hx]
        cases p <;> by_cases he : j.2 = a j.1 <;> by_cases hm : j.1 ∈ l <;>
          simp [hx,he,hm,unitChange] <;> omega

lemma block_tree {k : ℕ} (hk : 0 < k) (a : Association k) :
    ∃ T, assembledTree a = some T ∧ ∀ j p, unitMessage (privateColumn j) T p =
      3*(k-1) + 1 + if p = true ∧ j.2 ≠ a j.1 then 1 else 0 := by
  have hh (j) := block_list a j (List.finRange k) (List.nodup_finRange k)
  change ∃ T, joinBlocks ((List.finRange k).map (singleBlock a)) = some T ∧ _
  cases h : joinBlocks ((List.finRange k).map (singleBlock a)) with
  | none =>
    specialize hh (⟨0,hk⟩,0)
    rw [h] at hh
    have he : List.finRange k = [] := hh
    have hu := congrArg List.length he
    simp at hu
    omega
  | some T =>
    refine ⟨T,rfl,fun j => ?_⟩
    specialize hh j
    rw [h] at hh
    simpa using hh

/-- `many` Every binary exterior word has an explicit score for each represented topology. -/
theorem external_profile {k : ℕ} (hk : 0 < k) (a : Association k) (x : ExternalWord k) :
    externalProfile a x = blockFloor k + ∑ i, wordPenalty a x i := by
  obtain ⟨T,hT,h⟩ := block_tree hk a
  simp only [externalProfile,hT,h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp [wordPenalty,blockFloor,BlockSite]
  ring

lemma indicator_penalty {k : ℕ} (a b : Association k) (i : Fin k) :
    wordPenalty a (indicatorWord b) i = if a i ≠ b i then 1 else 0 := by
  have inner (u v : Fin 3) :
      (∑ j : Fin 3, if decide (j = v) = true ∧ j ≠ u then 1 else 0) =
        if u ≠ v then (1:ℕ) else 0 := by
    fin_cases u <;> fin_cases v <;> simp only [Fin.sum_univ_succ] <;> decide
  exact inner (a i) (b i)

/-- `many` A designated exterior word penalizes exactly the blocks with the wrong resolution. -/
theorem private_block_scores {k : ℕ} (hk : 0 < k)
    (association desired : Fin k → Fin 3) :
    blockProfile association desired = blockFloor k +
      (Finset.univ.filter fun j => association j ≠ desired j).card := by
  change externalProfile association (indicatorWord desired) = _
  rw [external_profile hk]
  simp only [indicator_penalty,sum_boole,Nat.cast_id]

lemma dissimilarity_zero {k : ℕ} (a b : Association k) : dissimilarity a b = 0 ↔ a = b := by
  simp [dissimilarity,filter_eq_empty_iff,funext_iff]

/-- `many` Every one of the legal topologies is necessary in an exact retained list. -/
theorem explicit_profile_list_requires_every_topology {k : ℕ} (hk : 0 < k)
    (kept : Finset (Fin k → Fin 3)) (hkept : kept.Nonempty)
    (h : ∀ desired, kept.inf' hkept (fun association => blockProfile association desired) =
      blockFloor k) :
    kept = Finset.univ ∧ kept.card = 3 ^ k := by
  have he : kept = univ := by
    apply eq_univ_of_forall
    intro d
    obtain ⟨a,ha,hmin⟩ := exists_mem_eq_inf' hkept (fun a => blockProfile a d)
    have hx : dissimilarity a d = 0 := by
      have h1 : blockProfile a d = blockFloor k + dissimilarity a d := private_block_scores hk a d
      have he := h1.symm.trans (hmin.symm.trans (h d))
      omega
    rwa [← (dissimilarity_zero a d).mp hx]
  exact ⟨he,by simp [he]⟩

end CompartmentProfilesProof
