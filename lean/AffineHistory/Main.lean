module
public import AffineHistory.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort

public section
namespace AffineHistory

theorem active_iff {k} (h : List (Mask k)) (i j : Fin k) :
    active i j h = true ↔ ages h i < ages h j := by
  induction h with
  | nil => simp [active, ages]
  | cons s h ih =>
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp_all [active, ages, List.findIdx_cons]

theorem openings_exact {k} (h : List (Mask k)) (s : Mask k) :
    openings (ages h) s = projectedOpenings h s := by
  unfold openings projectedOpenings
  congr 1
  funext i
  congr 1
  ext j
  simp [← not_lt, ← active_iff]

theorem move_ages {k} (h : List (Mask k)) (s : Mask k) :
    move (ages h) s = ages (s :: h) := by
  funext i
  by_cases hi : i ∈ s <;> simp [move, ages, List.findIdx_cons, hi]

theorem future_exact {k} (h f : List (Mask k)) :
    future (ages h) f = projectedFuture h f := by
  induction f generalizing h with
  | nil => rfl
  | cons s f ih => simp [future, projectedFuture, openings_exact, move_ages, ih]

private theorem move_congr {k} {a b : Ages k} (hab : sameShape a b) (s : Mask k) :
    sameShape (move a s) (move b s) := by
  intro i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [move, hi, hj, hab i j]

private theorem openings_congr {k} {a b : Ages k} (hab : sameShape a b) (s : Mask k) :
    openings a s = openings b s := by
  unfold openings
  congr 1
  funext i
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => by simpa only [not_lt] using not_congr (hab i j)

private theorem future_congr {k} {a b : Ages k} (hab : sameShape a b) (f : List (Mask k)) :
    future a f = future b f := by
  induction f generalizing a b with
  | nil => rfl
  | cons s f ih => simp [future, openings_congr hab, ih (move_congr hab s)]

private def lower {k} (a : Ages k) (i : Fin k) : Mask k :=
  Finset.univ.filter (fun j => a j ≤ a i)

private theorem probe_eq {k} (a : Ages k) (i : Fin k) :
    openings a {i} + 1 = (lower a i).card := by
  have h : (Finset.univ.filter (fun j => j ≠ i ∧ a j ≤ a i)) = (lower a i).erase i := by
    ext j
    simp [lower]
  have hi : i ∈ lower a i := by simp [lower]
  simpa [openings, h] using Finset.card_erase_add_one hi

private theorem lower_lt {k} (a : Ages k) (i j : Fin k) :
    (lower a i).card < (lower a j).card ↔ a i < a j := by
  have mono : ∀ u v, a u ≤ a v → lower a u ⊆ lower a v := by
    intro u v huv t ht
    simp [lower] at ht ⊢
    exact ht.trans huv
  constructor
  · intro h
    by_contra! hn
    exact (Nat.not_lt_of_ge (Finset.card_le_card (mono j i hn))) h
  · intro h
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨mono i j h.le, ?_⟩
    intro he
    have hj : j ∈ lower a i := he ▸ (by simp [lower])
    simp [lower] at hj
    omega

/-- The ordered partition is precisely the quotient by equality of all future opening counts.
    Each unequal pair already has a one-column singleton witness. -/
theorem shape_characterization {k} (a b : Ages k) :
    (sameShape a b ↔ ∀ f, future a f = future b f) ∧
    (sameShape a b ↔ ∀ i, openings a {i} = openings b {i}) := by
  have probes : (∀ i, openings a {i} = openings b {i}) → sameShape a b := by
    intro h i j
    have hc (t : Fin k) : (lower a t).card = (lower b t).card := by
      rw [← probe_eq, ← probe_eq, h t]
    rw [← lower_lt, ← lower_lt, hc i, hc j]
  constructor
  · exact ⟨future_congr, fun h => probes (fun i => by simpa [future] using h [{i}])⟩
  · exact ⟨fun h i => openings_congr h {i}, probes⟩

/-- Every ordered partition occurs at the same coordinate (one advance in each row). -/
theorem realizes_shape {k m} (rank : Fin k → Fin m) (onto : Function.Surjective rank) :
    (∀ s ∈ blockHistory rank, s.Nonempty) ∧
    (∀ i, ((blockHistory rank).filter (fun s => decide (i ∈ s))).length = 1) ∧
    (∀ i, ages (blockHistory rank) i = (rank i).val) := by
  constructor
  · intro s hs
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨i, hi⟩ := onto t
    exact ⟨i, by simpa using hi⟩
  constructor
  · intro i
    rw [blockHistory, List.ofFn_eq_map, ← List.countP_eq_length_filter, List.countP_map]
    simpa [List.count, Function.comp_def, Bool.beq_eq_decide_eq, eq_comm] using List.count_finRange (rank i)
  · intro i
    unfold ages
    apply (List.findIdx_eq (by simp [blockHistory])).mpr
    simp [blockHistory]
    intro j hj he
    have hv : (rank i).val = j := congrArg Fin.val he
    omega
theorem completed_probe {k} (a : Ages k) (i : Fin k) :
    future a (probeFinish i) = openings a {i} + (k - 1) := by
  have hj (j : Fin k) (hj : j ≠ i) :
      (Finset.univ.filter (fun t => t ∉ Finset.univ.erase i ∧
        move a {i} t ≤ move a {i} j)) = {i} := by
    ext t
    by_cases ht : t = i <;> simp [move, ht, hj]
  have he : openings (move a {i}) (Finset.univ.erase i) =
      ∑ _j ∈ (Finset.univ.erase i : Mask k), 1 := by
    apply Finset.sum_congr rfl
    intro j hmem
    rw [hj j (Finset.mem_erase.mp hmem).1, Finset.card_singleton]
  simp [future, probeFinish, he]

theorem completed_shape {k} (a b : Ages k) :
    sameShape a b ↔ ∀ i, future a (probeFinish i) = future b (probeFinish i) := by
  constructor
  · intro h i
    exact future_congr h _
  · intro h
    apply (shape_characterization a b).2.mpr
    intro i
    simpa [completed_probe] using h i

theorem probe_legal {k} (hk : 2 ≤ k) (i : Fin k) :
    (∀ s ∈ probeFinish i, s.Nonempty) ∧
    (∀ j, ((probeFinish i).filter (fun s => decide (j ∈ s))).length = 1) := by
  constructor
  · intro s hs
    simp only [probeFinish, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact Finset.singleton_nonempty _
    · apply Finset.card_pos.mp
      simp
      omega
  · intro j
    by_cases hj : j = i <;> simp [probeFinish, hj]

theorem affine_cost_shape {k} (a b : Ages k) (base : List (Mask k) → Nat)
    {g : Nat} (hg : 0 < g) : sameShape a b ↔
      ∀ i, base (probeFinish i) + g * future a (probeFinish i) =
        base (probeFinish i) + g * future b (probeFinish i) := by
  rw [completed_shape]
  simp [Nat.mul_left_cancel_iff hg]

/-- Any state that predicts aggregate continuation costs on two-character strings
    contains an injective copy of the set of ordered partitions. -/
theorem memory_lower_bound {k} (hk : 2 ≤ k) {M : Type*} (encode : List (Mask k) → M)
    (predict : M → Fin k → Nat) (base : List (Mask k) → Nat) {g : Nat} (hg : 0 < g)
    (correct : ∀ h, midpoint h → ∀ i, (∀ s ∈ probeFinish i, s.Nonempty) →
      predict (encode h) i = base (probeFinish i) + g * future (ages h) (probeFinish i)) :
    Nonempty (Shapes k ↪ M) := by
  classical
  have realize (r : Shapes k) :
      ∃ h : List (Mask k), midpoint h ∧ ∀ i j, r.val i j ↔ ages h i < ages h j := by
    obtain ⟨m, rank, onto, hr⟩ := r.property
    obtain ⟨hn, hc, ha⟩ := realizes_shape rank onto
    exact ⟨blockHistory rank, ⟨hn, hc⟩, fun i j => by rw [ha, ha]; exact hr i j⟩
  choose history legal order using realize
  refine ⟨⟨fun r => encode (history r), ?_⟩⟩
  intro r u he
  change encode (history r) = encode (history u) at he
  have eqShape : sameShape (ages (history r)) (ages (history u)) :=
    (affine_cost_shape _ _ base hg).mpr (fun i => by
      have ok := (probe_legal hk i).1
      rw [← correct _ (legal r) i ok, ← correct _ (legal u) i ok, he])
  apply Subtype.ext
  funext i j
  exact propext ((order r i j).trans ((eqShape i j).trans (order u i j).symm))

/-- Ordered partitions also suffice, even to predict the cost of every finite suffix. -/
theorem memory_upper_bound (k : Nat) :
    ∃ (encode : List (Mask k) → Shapes k) (predict : Shapes k → List (Mask k) → Nat),
      ∀ h f, predict (encode h) f = projectedFuture h f := by
  classical
  have present (a : Ages k) : ∃ r : Shapes k, ∀ i j, r.val i j ↔ a i < a j := by
    let levels := Finset.univ.image a
    let vals (i : Fin k) : levels := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    let sorted := levels.orderIsoOfFin rfl
    let rank (i : Fin k) := sorted.symm (vals i)
    have hs : Function.Surjective rank := by
      intro t
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (sorted t).property
      have hv : vals i = sorted t := Subtype.ext hi
      exact ⟨i, by simp [rank, hv]⟩
    refine ⟨⟨fun i j => a i < a j, levels.card, rank, hs, ?_⟩, fun _ _ => Iff.rfl⟩
    intro i j
    change vals i < vals j ↔ sorted.symm (vals i) < sorted.symm (vals j)
    exact sorted.symm.lt_iff_lt.symm
  have repr (r : Shapes k) : ∃ a : Ages k, ∀ i j, r.val i j ↔ a i < a j := by
    obtain ⟨_, rank, _, hr⟩ := r.property
    exact ⟨fun i => (rank i).val, hr⟩
  choose shape hs using present
  choose profile hp using repr
  refine ⟨fun h => shape (ages h), fun r => future (profile r), ?_⟩
  intro h f
  rw [← future_exact]
  apply future_congr
  intro i j
  exact ((hp _ i j).symm.trans (hs _ i j))

end AffineHistory
