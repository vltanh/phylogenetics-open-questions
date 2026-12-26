import TripletHardness.Decode

namespace TripletHardness
open Taxon

lemma bit_nonnegative (P : Prop) : 0 ≤ bit P := by
  classical
  by_cases h : P <;> simp [bit,h]

lemma bit_le_one (P : Prop) : bit P ≤ 1 := by
  classical
  by_cases h : P <;> simp [bit,h]

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  classical
  by_cases hp : P
  · simp [bit,hp,h hp]
  · simpa [bit,hp] using bit_nonnegative Q

lemma anchorCount_eq {α : Type} {N : GallCode (Taxon α)} (h : Scaffold N) :
    anchorCount N = 4 := by
  rcases h with ⟨h2,h4,h3,h7⟩
  norm_num [anchorCount,bit,h2,h4,h3,h7]

lemma anchorCount_le {α : Type} (N : GallCode (Taxon α)) : anchorCount N ≤ 4 := by
  have h2 := bit_le_one (Displays N a b z)
  have h3 := bit_le_one (Displays N b z a)
  have h4 := bit_le_one (Displays N a z c)
  have h7 := bit_le_one (Displays N c z b)
  unfold anchorCount
  linarith

lemma bad_anchorCount {α : Type} (N : GallCode (Taxon α)) (h : ¬Scaffold N) :
    anchorCount N ≤ 3 := by
  classical
  unfold Scaffold at h
  unfold anchorCount bit
  split_ifs <;> simp_all <;> norm_num

lemma guardCount_le {α : Type} (N : GallCode (Taxon α)) (v : α) :
    guardCount N v ≤ 2 := by
  have h1 := bit_le_one (Displays N (var v) b a)
  have h2 := bit_le_one (Displays N b z (var v))
  unfold guardCount
  linarith

lemma good_guardCount {α : Type} {N : GallCode (Taxon α)} {v : α} (h : Good N v) :
    guardCount N v = 2 := by
  norm_num [guardCount,bit,h.1,h.2]

lemma bad_guardCount {α : Type} {N : GallCode (Taxon α)} {v : α} (h : ¬Good N v) :
    guardCount N v ≤ 1 := by
  classical
  unfold Good at h
  unfold guardCount bit
  split_ifs <;> simp_all <;> norm_num

lemma total_nonnegative {n : ℕ} {W : Weights n} (hW : Nonnegative W) : 0 ≤ total W := by
  exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => hW u v))

lemma orderScore_nonnegative {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (r : Fin n → ℕ) : 0 ≤ orderScore W r := by
  exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
    mul_nonneg (hW u v) (bit_nonnegative _)))

lemma weighted_constant {n : ℕ} (W : Weights n) (c : ℚ) :
    (∑ u, ∑ v, W u v * c) = c * total W := by
  unfold total
  simp_rw [← Finset.sum_mul]
  exact mul_comm _ _

lemma weighted_shift {n : ℕ} (W : Weights n) (c : ℚ) (f : Fin n → Fin n → ℚ) :
    (∑ u, ∑ v, W u v * (c + f u v)) =
      c * total W + ∑ u, ∑ v, W u v * f u v := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [weighted_constant]

/-- The loss of either endpoint guard pays for an arbitrary data observation. -/
lemma edge_repair {n : ℕ} (N : GallCode (Taxon (Fin n))) (r : Fin n → ℕ)
    (hr : ∀ u v, Good N u → Good N v → Displays N z (var v) (var u) → r u < r v)
    (u v : Fin n) :
    guardCount N u + guardCount N v + bit (Displays N z (var v) (var u)) ≤
      4 + bit (r u < r v) := by
  classical
  have hu2 := guardCount_le N u
  have hv2 := guardCount_le N v
  have hd := bit_le_one (Displays N z (var v) (var u))
  have ho := bit_nonnegative (r u < r v)
  by_cases hu : Good N u
  · by_cases hv : Good N v
    · have hu' := good_guardCount hu
      have hv' := good_guardCount hv
      have hdo := bit_mono (hr u v hu hv)
      linarith
    · have hv1 := bad_guardCount hv
      linarith
  · have hu1 := bad_guardCount hu
    linarith

/-- Polynomial decoding inequality, uniformly over all finite gall codes. -/
theorem repair {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (N : GallCode (Taxon (Fin n))) :
    ∃ r : Fin n → ℕ, networkScore W N ≤ 8 * total W + orderScore W r := by
  classical
  have hm := total_nonnegative hW
  by_cases hs : Scaffold N
  · rcases guarded_data_order N hs with ⟨r,hr⟩
    refine ⟨r, ?_⟩
    have hg : (∑ u, ∑ v, W u v *
        (guardCount N u + guardCount N v + bit (Displays N z (var v) (var u)))) ≤
        ∑ u, ∑ v, W u v * (4 + bit (r u < r v)) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (edge_repair N r hr u v) (hW u v)
    rw [weighted_shift] at hg
    have ha := anchorCount_eq hs
    unfold networkScore
    rw [ha]
    change total W * 4 + _ ≤ 8 * total W + _
    change _ ≤ 4 * total W + orderScore W r at hg
    linarith
  · refine ⟨fun _ => 0, ?_⟩
    have ha : total W * anchorCount N ≤ total W * 3 :=
      mul_le_mul_of_nonneg_left (bad_anchorCount N hs) hm
    have hg : (∑ u, ∑ v, W u v *
        (guardCount N u + guardCount N v + bit (Displays N z (var v) (var u)))) ≤
        ∑ u, ∑ v, W u v * 5 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      have hu := guardCount_le N u
      have hv := guardCount_le N v
      have hd := bit_le_one (Displays N z (var v) (var u))
      apply mul_le_mul_of_nonneg_left _ (hW u v)
      linarith
    rw [weighted_constant] at hg
    have ho := orderScore_nonnegative hW (fun _ => 0)
    unfold networkScore
    linarith

local instance canonicalHeightNeZero {n : ℕ} (r : Fin n → ℕ) :
    NeZero (canonical r).height := ⟨by simp [canonical]⟩

lemma canonical_before {n : ℕ} (r : Fin n → ℕ) (x y : Taxon (Fin n)) :
    Before (canonical r) 0 x y := by
  intro e he
  exact False.elim (not_lt_of_ge (Fin.zero_le e) he)

lemma canonical_display_of_port {n : ℕ} (r : Fin n → ℕ) (x y z : Taxon (Fin n))
    (h : portTriplet ((canonical r).address x 0) ((canonical r).address y 0)
      ((canonical r).address z 0)) : Displays (canonical r) x y z :=
  ⟨0,canonical_before r x y,canonical_before r x z,h⟩

lemma canonical_scaffold {n : ℕ} (r : Fin n → ℕ) : Scaffold (canonical r) := by
  have hb : 0 < Finset.univ.sup r + 2 := by omega
  unfold Scaffold
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply canonical_display_of_port
  all_goals simp [canonical,portTriplet,Prod.mk.injEq]
  all_goals omega

lemma canonical_good {n : ℕ} (r : Fin n → ℕ) (v : Fin n) : Good (canonical r) v := by
  have hv : r v ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ v)
  have h1 : 0 < r v + 1 := by omega
  have h2 : r v + 1 < Finset.univ.sup r + 2 := by omega
  constructor
  all_goals apply canonical_display_of_port
  all_goals simp [canonical,portTriplet,Prod.mk.injEq]
  all_goals omega

lemma canonical_data {n : ℕ} (r : Fin n → ℕ) (u v : Fin n) :
    Displays (canonical r) z (var v) (var u) ↔ r u < r v := by
  have hs : ¬((canonical r).address z 0 = (canonical r).address (var v) 0 ∧
      (canonical r).address z 0 = (canonical r).address (var u) 0) := by
    simp [canonical]
  rw [displays_at_split (canonical r) 0 z (var v) (var u)
    (canonical_before r z (var v)) (canonical_before r z (var u)) hs]
  change portTriplet none (some (false,r v + 1)) (some (false,r u + 1)) ↔ _
  rw [bottom_order]
  omega

/-- Every source ranking is realized with exactly the claimed baseline. -/
theorem canonical_score {n : ℕ} (W : Weights n) (r : Fin n → ℕ) :
    networkScore W (canonical r) = 8 * total W + orderScore W r := by
  have ha := anchorCount_eq (canonical_scaffold r)
  have hg : ∀ v, guardCount (canonical r) v = 2 := fun v => good_guardCount (canonical_good r v)
  unfold networkScore
  rw [ha]
  simp_rw [hg,canonical_data]
  norm_num only [show (2 : ℚ) + 2 = 4 by norm_num]
  rw [weighted_shift]
  unfold orderScore
  ring

/-- Attaining codes represent distinct leaves, even when source ranks tie. -/
theorem canonical_injective {n : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonical r).address := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  cases x <;> cases y <;> simp_all [canonical,Prod.mk.injEq]
  all_goals first
    | rfl
    | (rename_i u v; have huv : u.val = v.val := by omega; exact congrArg Taxon.var (Fin.ext huv))
    | (rename_i v; have hv : r v ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ v); omega)

end TripletHardness
