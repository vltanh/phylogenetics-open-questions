module

public import LikelihoodMST.Mixture

@[expose] public noncomputable section

namespace LikelihoodMST

section Recursion

variable {I E A : Type} [Fintype A]
  [DecidableEq I] [DecidableEq A]
  {K : E → A → A → ℝ} {x : I → A}

private theorem nonneg (hK : Balanced K) (s : Finset I) (t : Tree I E) (a : A) :
    0 ≤ msg K x s t a := by
  induction t generalizing a with
  | here i => simp only [msg]; split <;> simp
  | join t u ht hu => exact mul_nonneg (ht a) (hu a)
  | step e t ih =>
    simp only [msg]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ((hK.1 e a).1 b) (ih b)

private theorem off (hK : Balanced K) (s : Finset I) (t : Tree I E)
    (ht : active s t = false) (a : A) : msg K x s t a = 1 := by
  induction t generalizing a with
  | here i =>
    simp [active] at ht
    simp [msg, ht]
  | join t u it iu =>
    simp [active] at ht
    simp only [msg, it ht.1, iu ht.2, one_mul]
  | step e t ih =>
    simp only [active] at ht
    simp only [msg, ih ht, mul_one, (hK.1 e a).2]

private theorem belowSum (hK : Balanced K) (s : Finset I) (t : Tree I E) (a : A) :
    msg K x s t a ≤ mass K x s t :=
  Finset.single_le_sum (f := msg K x s t) (fun b _ => nonneg hK s t b) (Finset.mem_univ a)

private theorem joined [DecidableEq E] {s u : Finset E} {f g : E → ℝ}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) :
    (∑ e ∈ s, f e) + (∑ e ∈ u, g e) ≤ ∑ e ∈ s ∪ u, (f e + g e) := by
  rw [Finset.sum_add_distrib]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun e _ _ => hf e))
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun e _ _ => hg e))

variable [Fintype I] [Fintype E] [DecidableEq E]

private def Charges (K : E → A → A → ℝ) (x : I → A) (t : Tree I E)
    (a : A) (w : E → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∑ e, w e) = -Real.log (msg K x Finset.univ t a) ∧
    ∀ s, 0 < msg K x s t a ∧
      -Real.log (msg K x s t a) ≤ ∑ e ∈ paths s t, w e ∧
      -Real.log (mass K x s t) ≤ ∑ e ∈ spanEdges s t, w e

private theorem atFork (hK : Balanced K) {a : A} {t u : Tree I E} {v w : E → ℝ}
    (ht : Charges K x t a v) (hu : Charges K x u a w) :
    Charges K x (.join t u) a (fun e => v e + w e) := by
  refine ⟨fun e => add_nonneg (ht.1 e) (hu.1 e), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ht.2.1, hu.2.1, msg, Real.log_mul
      (ht.2.2 _).1.ne' (hu.2.2 _).1.ne', neg_add]
  intro s
  obtain ⟨pt, vt, st⟩ := ht.2.2 s
  obtain ⟨pu, vu, su⟩ := hu.2.2 s
  have pos : 0 < msg K x s (.join t u) a := by rw [msg]; exact mul_pos pt pu
  have path : -Real.log (msg K x s (.join t u) a) ≤
      ∑ e ∈ paths s (.join t u), (v e + w e) := by
    rw [msg, Real.log_mul pt.ne' pu.ne', neg_add, paths]
    exact (add_le_add vt vu).trans (joined ht.1 hu.1)
  refine ⟨pos, path, ?_⟩
  rw [spanEdges]
  split
  · exact (neg_le_neg (Real.log_le_log pos (belowSum hK s _ a))).trans path
  · rename_i no
    have nv : ∀ e ∈ spanEdges s t, 0 ≤ v e := fun e _ => ht.1 e
    have nw : ∀ e ∈ spanEdges s u, 0 ≤ w e := fun e _ => hu.1 e
    refine le_trans ?_ (joined ht.1 hu.1)
    by_cases it : active s t = false
    · have eq : mass K x s (.join t u) = mass K x s u := by
        simp only [mass, msg, off (x := x) hK s t it, one_mul]
      rw [eq]
      exact su.trans (le_add_of_nonneg_left (Finset.sum_nonneg nv))
    · have iu : active s u = false := by simpa [Bool.eq_true_of_not_eq_false it] using no
      have eq : mass K x s (.join t u) = mass K x s t := by
        simp only [mass, msg, off (x := x) hK s u iu, mul_one]
      rw [eq]
      exact st.trans (le_add_of_nonneg_right (Finset.sum_nonneg nw))

private theorem atStep (hK : Balanced K) {a : A} {t : Tree I E} {e : E}
    (hp : 0 < msg K x Finset.univ (.step e t) a)
    (ih : ∀ b, 0 < msg K x Finset.univ t b → ∃ w, Charges K x t b w) :
    ∃ w, Charges K x (.step e t) a w := by
  have ext (b : A) : ∃ w, 0 < msg K x Finset.univ t b → Charges K x t b w := by
    by_cases pos : 0 < msg K x Finset.univ t b
    · obtain ⟨w, hw⟩ := ih b pos
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (pos h).elim⟩
  choose v hv using ext
  rw [msg] at hp
  obtain ⟨q, c, hq, supp, hc, eq, cmp⟩ :=
    log_mixture (K e a) (msg K x Finset.univ t) (hK.1 e a) (nonneg hK _ t) hp
  let w (l : E) := ∑ b, q b * v b l
  let charge (l : E) := if l = e then c else 0
  have hn (l) : 0 ≤ charge l := by unfold charge; split <;> simp [hc]
  have hw (l) : 0 ≤ w l := by
    refine Finset.sum_nonneg fun b _ => ?_
    rcases (hq.1 b).eq_or_lt with hz | h
    · rw [← hz, zero_mul]
    exact mul_nonneg h.le ((hv b (supp b h)).1 l)
  have agg (d : Finset E) : (∑ l ∈ d, w l) = ∑ b, q b * ∑ l ∈ d, v b l := by
    simp only [w, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨fun l => charge l + w l, fun l => add_nonneg (hn l) (hw l), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, msg, eq, agg]
    congr 1
    · simp [charge]
    apply Finset.sum_congr rfl
    intro b _
    rcases (hq.1 b).eq_or_lt with hz | h
    · simp only [← hz, zero_mul]
    exact congrArg (q b * ·) (hv b (supp b h)).2.1
  intro s
  obtain ⟨ps, cs⟩ := cmp (msg K x s t) (nonneg hK _ t) (fun b hb => ((hv b hb).2.2 s).1)
  refine ⟨by rwa [msg], ?_, ?_⟩
  · by_cases on : active s t = true
    · have cc : (∑ l ∈ ({e} : Finset E), charge l) = c := by simp [charge]
      rw [msg, paths, ite_eq_left on, ← Finset.singleton_union]
      refine cs.trans (le_trans ?_ (joined hn hw))
      rw [cc, agg]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro b _
      rcases (hq.1 b).eq_or_lt with hz | h
      · simp only [← hz, zero_mul, le_refl]
      exact mul_le_mul_of_nonneg_left (((hv b (supp b h)).2.2 s).2.1) h.le
    · have inactive : active s (.step e t) = false := by simp [active, on]
      rw [off hK s _ inactive a, Real.log_one, neg_zero]
      exact Finset.sum_nonneg fun l _ => add_nonneg (hn l) (hw l)
  · have marginal : mass K x s (.step e t) = mass K x s t := by
      simp only [mass, msg]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hK.2, one_mul]
    rw [marginal, spanEdges, Finset.sum_add_distrib, agg]
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => hn l))
    calc
      _ = ∑ b, q b * -Real.log (mass K x s t) := by rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rcases (hq.1 b).eq_or_lt with hz | h
        · simp only [← hz, zero_mul, le_refl]
        exact mul_le_mul_of_nonneg_left (((hv b (supp b h)).2.2 s).2.2) h.le

private theorem recursion (hK : Balanced K) (t : Tree I E) (a : A)
    (hp : 0 < msg K x Finset.univ t a) : ∃ w, Charges K x t a w := by
  induction t generalizing a with
  | here i =>
    have hx : x i = a := by
      by_contra ne
      simp [msg, ne] at hp
    refine ⟨0, fun _ => le_rfl, by simp [msg, hx], ?_⟩
    intro s
    have hm : 1 ≤ mass K x s (.here i) := by
      simpa [msg, hx] using belowSum (x := x) hK s (.here i) a
    simp [msg, hx, Real.log_nonneg hm]
  | join t u it iu =>
    rw [msg] at hp
    have pt := pos_of_mul_pos_left hp (nonneg hK _ u a)
    have pu := pos_of_mul_pos_right hp (nonneg hK _ t a)
    obtain ⟨v, hv⟩ := it a pt
    obtain ⟨w, hw⟩ := iu a pu
    exact ⟨_, atFork hK hv hw⟩
  | step e t it => exact atStep hK hp it

end Recursion

/-- Allocation of a single observed column on a rooted tree. Paper `lem:allocation`. -/
theorem column_allocation {I E A : Type} [Fintype I] [Fintype E] [Fintype A]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (x : I → A) (i : I) (u : Tree I E)
    (h : 0 < mass K x Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, (∀ s, 0 < mass K x s (.join (.here i) u)) ∧
      Allocated (.join (.here i) u) (fun s => -Real.log (mass K x s (.join (.here i) u))) w := by
  let t := Tree.join (.here i) u
  have eq : mass K x Finset.univ t = msg K x Finset.univ t (x i) := by
    unfold mass
    apply Finset.sum_eq_single (x i)
    · intro b _ hb
      simp [t, msg, Ne.symm hb]
    · simp
  obtain ⟨w, hw⟩ := recursion (x := x) hK t (x i) (eq ▸ h)
  exact ⟨w, fun s => ((hw.2.2 s).1).trans_le (belowSum hK s t _), hw.1,
    hw.2.1.trans (congrArg (fun z => -Real.log z) eq.symm), fun s => (hw.2.2 s).2.2⟩

/-- Simultaneous span bounds for an alignment. Paper `lem:allocation`. -/
theorem allocate {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u) (fun s => loss K X s (.join (.here i) u)) w := by
  choose w hw using fun j => column_allocation K hK (X j) i u (h j)
  refine ⟨fun e => ∑ j, w j e, fun e => Finset.sum_nonneg fun j _ => (hw j).2.1 e,
    ?_, ?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hw j).2.2.1
  · intro s
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (hw j).2.2.2 s

/-- Allocation with integer pattern multiplicities. Paper `lem:allocation`. -/
theorem counted_allocation {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) (n : J → ℕ) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u)
      (fun s => ∑ j, (n j : ℝ) * -Real.log (mass K (X j) s (.join (.here i) u))) w := by
  let Y (p : Σ j, Fin (n j)) := X p.1
  obtain ⟨w, hw⟩ := allocate K hK Y i u (fun p => h p.1)
  have eq : loss K Y = fun s t => ∑ j, (n j : ℝ) * -Real.log (mass K (X j) s t) := by
    funext s t
    simp [loss, Fintype.sum_sigma, Y, nsmul_eq_mul]
  rw [eq] at hw
  exact ⟨w, hw⟩

end LikelihoodMST
