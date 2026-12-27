module

public import OrderedDisplays.Colors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {L : Type} {x y : L} {a b c d t : Hierarchy L} {p q r s : ℝ} {m : ℕ} [DecidableEq L]

open Hierarchy

lemma align (hm : Odd m) (hs : Valid (fork p r a b)) (ht : Valid (fork q r c d))
    (h : Agreement m (fork p r a b) (fork q r c d)) (hx : x ∈ labels a) (hy : x ∈ labels c) :
    (∀ i, i ∈ labels a ↔ i ∈ labels c) ∧ (∀ i, i ∈ labels b ↔ i ∈ labels d) := by
  have mem := h.mem hs ht
  have ha : ∀ i ∈ labels a, i ∈ labels c :=
    fun i hi => (child_constant hm hs ht h x hx i hi).mp hy
  obtain ⟨u,hu⟩ := labels_nonempty d
  have hb : u ∈ labels b := by
    have hh := (mem u).mpr (memR hu)
    rw [labels,List.mem_append] at hh
    exact hh.resolve_left fun h' => ht.noL hu (ha u h')
  have hd : ∀ i ∈ labels b, i ∈ labels d :=
    fun i hi => (child_constant hm hs.flip ht.flip h.flip_both u hb i hi).mp hu
  constructor
  · intro i
    refine ⟨ha i,fun hi => ?_⟩
    have hi' := (mem i).mpr (memL hi)
    rw [labels,List.mem_append] at hi'
    exact hi'.resolve_right fun h' => ht.noR hi (hd i h')
  · intro i
    refine ⟨hd i,fun hi => ?_⟩
    have hi' := (mem i).mpr (memR hi)
    rw [labels,List.mem_append] at hi'
    exact hi'.resolve_left fun h' => ht.noL hi (ha i h')

lemma child_mass (hs : Valid (fork p r a b)) (ht : Valid (fork q r c d))
    (h : Agreement m (fork p r a b) (fork q r c d))
    (hk : ∀ i, i ∈ labels a ↔ i ∈ labels c) : p = q := by
  let U := (labels a).toFinset
  have h₁ : (∑ i ∈ U, marginal i a) = 1 :=
    total_mass fun _ hi => List.mem_toFinset.mpr hi
  have h₂ : (∑ i ∈ U, marginal i c) = 1 :=
    total_mass fun _ hi => List.mem_toFinset.mpr ((hk _).mpr hi)
  calc
    p = ∑ i ∈ U, p * marginal i a := by rw [← Finset.mul_sum,h₁,mul_one]
    _ = ∑ i ∈ U, q * marginal i c := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hx := List.mem_toFinset.mp hi
      rw [← marginal_L hs hx,← marginal_L ht ((hk _).mp hx),h.mass]
    _ = q := by rw [← Finset.mul_sum,h₂,mul_one]

lemma child_agreement (hm : Odd m) (hs : Valid (fork p r a b)) (ht : Valid (fork p r c d))
    (h : Agreement m (fork p r a b) (fork p r c d))
    (hv : 1 < m ∨ 0 < p + (1-p)*r) (hk : ∀ i, i ∈ labels a ↔ i ∈ labels c) :
    Agreement m a c := by
  constructor
  · intro i
    by_cases hi : i ∈ labels a
    · have hh := h.mass i
      rw [marginal_L hs hi,marginal_L ht ((hk _).mp hi)] at hh
      exact mul_left_cancel₀ hs.switch.1.ne' hh
    · rw [marginal_zero hi,marginal_zero ((hk _).not.mp hi)]
  · intro i hi j hj hn k hl
    have hh := h.pair i (memL hi) j (memL hj) hn k hl
    rw [norm_L hs hi hj,norm_L ht ((hk _).mp hi) ((hk _).mp hj)] at hh
    exact mul_left_cancel₀ (hs.switch.factor_pos hm hv k hl).ne' hh

omit [DecidableEq L] in
lemma leaf_forces_leaf (i : L) (ht : Valid (fork q r c d))
    (h : ∀ x, x ∈ labels (fork q r c d) → x ∈ labels (leaf i)) : False := by
  obtain ⟨x,hx⟩ := labels_nonempty c
  obtain ⟨y,hy⟩ := labels_nonempty d
  have hx' := h x (memL hx)
  have hy' := h y (memR hy)
  simp [labels] at hx' hy'
  exact ht.separate hx hy (hx'.trans hy'.symm)

lemma same_of_agreement (hm : Odd m) (hs : Valid a) (ht : Valid t)
    (hv : 1 < m ∨ PositiveHold a) (h : Agreement m a t) : Same a t := by
  induction a generalizing t with
  | leaf i =>
    have mem := h.mem hs ht
    cases t with
    | leaf j =>
      have eq := (mem i).mp (by simp [labels])
      simp [labels] at eq
      exact eq ▸ Same.leaf i
    | fork _ _ _ _ => exact (leaf_forces_leaf i ht (fun x => (mem x).mpr)).elim
  | fork p r a b ia ib =>
    have mem := h.mem hs ht
    cases t with
    | leaf i => exact (leaf_forces_leaf i hs (fun x => (mem x).mp)).elim
    | fork q s c d =>
      have er := root_eq hm hs ht h
      subst s
      rw [PositiveHold] at hv
      have keep : ∀ {q : ℝ} {c d : Hierarchy L}, Valid (fork q r c d) →
          Agreement m (fork p r a b) (fork q r c d) →
          (∃ x ∈ labels a, x ∈ labels c) → p = q ∧ Same a c ∧ Same b d := by
        intro q c d ht h hx
        obtain ⟨x,hx,hy⟩ := hx
        have ⟨h₁,h₂⟩ := align hm hs ht h hx hy
        have eq := child_mass hs ht h h₁
        subst q
        have ha := child_agreement hm hs ht h (hv.imp_right fun e => e.1) h₁
        have hb := child_agreement hm hs.flip ht.flip h.flip_both
          (hv.imp_right fun e => by rw [sub_sub_cancel]; exact e.2.1) h₂
        exact ⟨rfl,ia hs.left ht.left (hv.imp_right fun e => e.2.2.1) ha,
          ib hs.right ht.right (hv.imp_right fun e => e.2.2.2) hb⟩
      obtain ⟨x,hx⟩ := labels_nonempty a
      have hy := (mem x).mp (memL hx)
      rw [labels,List.mem_append] at hy
      rcases hy with hy|hy
      · have ⟨ep,ha,hb⟩ := keep ht h ⟨x,hx,hy⟩
        subst q
        exact Same.keep p r ha hb
      · have ⟨ep,ha,hb⟩ := keep ht.flip h.flip_right ⟨x,hx,hy⟩
        have eq : q = 1-p := by rw [ep,sub_sub_cancel]
        subst q
        exact Same.swap p r ha hb

/-- Raw off-diagonal probabilities at lags m and 2m determine the hierarchy. -/
theorem two_lags (s t : Hierarchy L) (hs : Valid s) (ht : Valid t) (m : ℕ)
    (hm : Odd m) (hv : 1 < m ∨ PositiveHold s)
    (hπ : ∀ i, marginal i s = marginal i t)
    (hj : ∀ k : ℕ, k = m ∨ k = m*2 → ∀ i j, i ≠ j → joint k i j s = joint k i j t) :
    Same s t := by
  apply same_of_agreement hm hs ht hv
  refine ⟨hπ, ?_⟩
  intro i _ j _ hn k hk
  simp only [normalizedCross, hπ, hj k hk i j hn]

lemma shallow (ht : Valid t) (hd : depth t ≤ 1) (hx : x ∈ labels t) (hy : y ∈ labels t)
    (hn : x ≠ y) (k : ℕ) :
    normalizedCross t x y k = 1 - (1 - normalizedCross t x y 1)^k := by
  have unique : ∀ a : Hierarchy L, depth a ≤ 0 → x ∈ labels a → y ∈ labels a → False := by
    intro a h hi hj
    cases a with
    | leaf i =>
      simp [labels] at hi hj
      exact hn (hi.trans hj.symm)
    | fork _ _ _ _ => simp [depth] at h
  cases t with
  | leaf _ => exact (unique _ (by simp [depth]) hx hy).elim
  | fork p r a b =>
    rw [depth] at hd
    rw [labels,List.mem_append] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact (unique a (by omega) hx hy).elim
    · simp [norm_split ht hx hy]
    · rw [← norm_flip,← norm_flip (k := 1)]
      simp [norm_split ht.flip hx hy]
    · exact (unique b (by omega) hx hy).elim

theorem finite_hierarchy_reconstruction (s t : Hierarchy L) (hs : Valid s) (ht : Valid t)
    (d : ℕ) (hds : depth s ≤ d) (hdt : depth t ≤ d)
    (hm : ∀ i, marginal i s = marginal i t)
    (hj : ∀ (k : ℕ), k < 2 * 2^d → ∀ i j, joint k i j s = joint k i j t) :
    Same s t := by
  apply same_of_agreement (m := 3) (by exact ⟨1,rfl⟩) hs ht (.inl (by decide))
  refine ⟨hm, ?_⟩
  intro i hi j hj' hn k hk
  have eq : ∀ l, l < 2*2^d → normalizedCross s i j l = normalizedCross t i j l := by
    intro l hl
    simp only [normalizedCross,hj l hl,hm]
  by_cases hd : 2 ≤ d
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) hd
    exact eq _ (by omega)
  · have mem : ∀ i, i ∈ labels s ↔ i ∈ labels t := by
      intro x
      rw [support hs,support ht,hm]
    have h : 0 < 2^d := pow_pos (by decide) _
    rw [shallow hs (by omega) hi hj' hn,shallow ht (by omega) ((mem i).mp hi)
      ((mem j).mp hj') hn,eq 1 (by omega)]

end OrderedDisplays
