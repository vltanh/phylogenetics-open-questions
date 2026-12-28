module
public import MultifurcatingCounts.Defs
import all MultifurcatingCounts.Defs
public noncomputable section

namespace MultifurcatingCounts
open Filter

private theorem homeExists {n t : ℕ} {U : Set ℕ} {mixed : Bool}
    {G : Graph n t} (hG : Network U mixed G) (v : V n t) :
    ∃ leaf : V n t, leaf.val < n ∧
      Relation.ReflTransGen (fun child parent => (parent, child) ∈ G ∧ indeg G child = 1)
        leaf v := by
  classical
  obtain ⟨_, ⟨height, height_lt⟩, _, child_exists⟩ := hG
  let upper := ∑ v : V n t, height v
  have height_le (w : V n t) : height w ≤ upper :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (height x)) (Finset.mem_univ w)
  let incoming (child parent : V n t) := (parent, child) ∈ G ∧ indeg G child = 1
  refine (measure (fun w => upper - height w)).wf.induction
    (C := fun w => ∃ leaf : V n t, leaf.val < n ∧ Relation.ReflTransGen incoming leaf w) v ?_
  intro w ih
  by_cases hw : w.val < n
  · exact ⟨w, hw, .refl⟩
  obtain ⟨child, hEdge, hOne⟩ := child_exists w (Nat.le_of_not_gt hw)
  have hlt : height w < height child := height_lt (w, child) hEdge
  obtain ⟨leaf, hLeaf, hPath⟩ := ih child (by
    change upper - height child < upper - height w
    have := height_le child
    omega)
  exact ⟨leaf, hLeaf, hPath.tail ⟨hEdge, hOne⟩⟩

private theorem homeUnique {n t : ℕ} {G : Graph n t} {leaf a b : V n t}
    (ha : indeg G a ≠ 1) (hb : indeg G b ≠ 1)
    (hpa : Relation.ReflTransGen (fun child parent => (parent, child) ∈ G ∧ indeg G child = 1)
      leaf a)
    (hpb : Relation.ReflTransGen (fun child parent => (parent, child) ∈ G ∧ indeg G child = 1)
      leaf b) : a = b := by
  have unique_parent : Relator.RightUnique
      (fun child parent : V n t => (parent, child) ∈ G ∧ indeg G child = 1) := by
    intro child p q hp hq
    have hcard : (G.filter (fun e => e.2 = child)).card ≤ 1 := by
      change indeg G child ≤ 1
      exact hp.2.le
    have h := Finset.card_le_one_iff.mp hcard
      (Finset.mem_filter.mpr ⟨hp.1, rfl⟩) (Finset.mem_filter.mpr ⟨hq.1, rfl⟩)
    exact congrArg Prod.fst h
  rcases hpa.total_of_right_unique unique_parent hpb with hab | hba
  · rcases hab.cases_head with h | ⟨x, hx, _⟩
    · exact h
    · exact False.elim (ha hx.2)
  · rcases hba.cases_head with h | ⟨x, hx, _⟩
    · exact h.symm
    · exact False.elim (hb hx.2)

private theorem profileCard {n t : ℕ} {G : Graph n t} {d : List ℕ}
    (hd : profileOK d) (hp : hasProfile G d) :
    ((Finset.univ : Finset (V n t)).filter fun v => 2 ≤ indeg G v).card =
      d.length := by
  let retics := (Finset.univ : Finset (V n t)).filter fun v => 2 ≤ indeg G v
  have hMaps : (retics : Set (V n t)).MapsTo (indeg G) (d.toFinset : Set ℕ) := by
    intro v hv
    have hv' : 2 ≤ indeg G v := (Finset.mem_filter.mp hv).2
    have hpos : 0 < ((Finset.univ : Finset (V n t)).filter
        (fun w => indeg G w = indeg G v)).card := by
      exact Finset.card_pos.mpr ⟨v, by simp⟩
    rw [hp _ hv'] at hpos
    simpa using hpos
  change retics.card = d.length
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  calc
    _ = ∑ s ∈ d.toFinset, d.count s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : 2 ≤ s := hd _ (List.mem_toFinset.mp hs)
      rw [← hp s hs']
      congr 1
      ext v
      simp only [retics, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ hs', h⟩⟩
    _ = d.length := by simp

private theorem hasRoom {n t : ℕ} {U : Set ℕ} {mixed : Bool}
    {G : Graph n t} {d : List ℕ} (hG : Network U mixed G) (hd : profileOK d)
    (hp : hasProfile G d) : d.length + 1 ≤ n := by
  classical
  let root : V n t := ⟨n, by omega⟩
  have root_zero : indeg G root = 0 := by
    have hdegree : indeg G root = 0 ∧ outdeg G root = 1 := by
      simpa [root] using hG.2.2.1 root
    exact hdegree.1
  let retics := (Finset.univ : Finset (V n t)).filter fun v => 2 ≤ indeg G v
  have not_retic : root ∉ retics := by simp [retics, root_zero]
  let sources := insert root retics
  have hOrigins (v : sources) : indeg G v.val ≠ 1 := by
    have hv := Finset.mem_insert.mp v.property
    rcases hv with (h | h)
    · simp [h, root_zero]
    · have hi : 2 ≤ indeg G v.val := (Finset.mem_filter.mp h).2
      omega
  choose terminal hLabel hPath using fun v : sources => homeExists hG v.val
  let leafOf (v : sources) : Fin n := ⟨(terminal v).val, hLabel v⟩
  have leaf_injective : Function.Injective leafOf := by
    intro a b heq
    have coincident : terminal a = terminal b := by
      apply Fin.ext
      exact congrArg (fun f : Fin n => f.val) heq
    apply Subtype.ext
    exact homeUnique (hOrigins a) (hOrigins b) (hPath a) (coincident ▸ hPath b)
  have hbound := Fintype.card_le_of_injective leafOf leaf_injective
  rw [Fintype.card_coe, Fintype.card_fin, Finset.card_insert_of_notMem not_retic,
    profileCard hd hp] at hbound
  exact hbound

theorem coefficient_equation {k : ℕ} {U : Set ℕ} (hU : admissible U) (v : Index k) :
    localCoeff U v = rootStep U (localCoeff U) v := by
  sorry

theorem exact_formula (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) :
    (networkCount n d U mixed : ℚ) = formula n d U mixed := by
  sorry

/-- Distinct home origins have disjoint paths to their terminal leaves. -/
theorem home_bound (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) (hk : n ≤ d.length) :
    networkCount n d U mixed = 0 := by
  classical
  unfold networkCount countWhere
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro G h
  obtain ⟨hG, _, hProfile⟩ := (Finset.mem_filter.mp h).2
  have h := hasRoom hG hd hProfile
  omega

theorem fixed_profile (d : List ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hd : profileOK d) (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (networkCount n d U mixed : ℝ) / mainTerm n d U mixed tau)
      atTop (nhds 1) := by
  sorry

theorem root_concentration (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hne : d ≠ []) (hd : profileOK d) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (rootCount n d U mixed : ℝ) / (networkCount n d U mixed : ℝ) ≤ c / Real.sqrt n := by
  sorry

theorem rank_total (r : ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (rankCount n r U mixed : ℝ) / mainTerm n (List.replicate r 2) U mixed tau)
      atTop (nhds 1) := by
  sorry

theorem binary_concentration (r : ℕ) (U : Set ℕ) (mixed : Bool) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (networkCount n (List.replicate r 2) U mixed : ℝ) / (rankCount n r U mixed : ℝ) ≤ c/n := by
  sorry

end MultifurcatingCounts
