module

public import LinkedConcordance.RateDefs
public import LinkedConcordance.States
public import LinkedConcordance.Events

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p k : ℕ} (r : Rates m p k)

lemma intensity_nonneg (a : Event n m p) : 0 ≤ r.intensity a := by
  cases a with
  | coal b c => exact div_nonneg (r.pairNonneg _ _) (by norm_num)
  | cross b d => exact r.cutNonneg _ _

lemma flow_nonneg (u v : World n m p) : 0 ≤ r.flow u v := by
  exact Finset.sum_nonneg fun a _ => by split; exact intensity_nonneg _ _; exact le_rfl

lemma cost_nonneg (u : World n m p) : 0 ≤ r.cost u :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => r.mutNonneg j

/-- `thm:process` The total transition intensity is the sum over legal events. -/
theorem flow_mass (u : World n m p) :
    ∑ v, r.flow u v = r.out u := by
  unfold Rates.flow Rates.out
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : allowed u a
  · have hv : (nextState u.val a).Valid := by
      cases a with
      | coal b c => exact (valid_merge u.property h.1 h.2.1 h.2.2).1
      | cross b d => exact valid_split u.property h.1 _ h.2.1 h.2.2
    let w : World n m p := ⟨nextState u.val a, hv⟩
    have he (v : World n m p) : accepts u v a ↔ w = v :=
      ⟨fun hv' => Subtype.ext hv'.2, fun eq => ⟨h, congrArg Subtype.val eq⟩⟩
    simp [he, h]
  · simp [accepts, h]

/-- `thm:process` A finite common clock dominates all state rates. -/
theorem finite_budget (n : ℕ) : ∃ L : ℝ, r.Budget n L := by
  let f (u : World n m p) := r.out u + 2 * r.cost u
  have hf (u : World n m p) : 0 ≤ f u := by
    unfold f
    rw [← flow_mass]
    exact add_nonneg (Finset.sum_nonneg fun v _ => flow_nonneg _ _ _)
      (mul_nonneg (by norm_num) (cost_nonneg _ _))
  exact ⟨1 + ∑ u, f u, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun v _ => hf v), fun u =>
      le_trans (Finset.single_le_sum (fun v _ => hf v) (Finset.mem_univ u))
        (le_add_of_nonneg_left zero_le_one)⟩

lemma graph_mass {L : ℝ} (last : Bool) (u : World n m p) :
    ∑ v, r.graph L last u v = if terminal u && last then 0 else 1 := by
  cases h : terminal u with
  | false =>
    simp [Rates.graph, h, Finset.sum_add_distrib, ← Finset.sum_div, flow_mass]
  | true =>
    cases last <;> simp [Rates.graph, h, Matrix.one_apply]

lemma flip_mass {L : ℝ} (u : World n m p) :
    ∑ d, r.flips L u d = if terminal u then 0 else r.cost u / L := by
  cases h : terminal u with
  | true => simp [Rates.flips, h]
  | false =>
    simp only [Rates.flips, h, Bool.false_eq_true, ite_false]
    rw [Finset.sum_comm]
    unfold Rates.cost
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_comm]
      simp [mul_div_assoc]

/-- `thm:process` The budget yields admissible probabilities of moves and flips. -/
theorem build_chain {L : ℝ} (h : r.Budget n L) (last : Bool) :
    ∃ c : Chain (World n m p) n k, r.matches L last c := by
  have hcost (u : World n m p) : 2 * (r.cost u / L) ≤ 1 - r.out u / L := by
    rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ h.1, one_mul, add_comm]
    exact h.2 u
  have hstay (u : World n m p) : 0 ≤ 1 - r.out u / L :=
    le_trans (mul_nonneg (by norm_num) (div_nonneg (cost_nonneg r u) h.1.le)) (hcost u)
  have hn (u v : World n m p) : 0 ≤ r.graph L last u v := by
    unfold Rates.graph
    rw [Matrix.of_apply]
    split
    · rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · apply add_nonneg _ (div_nonneg (flow_nonneg _ _ _) h.1.le)
      split
      · exact hstay u
      · exact le_rfl
  have hs : substochastic (r.graph L last : Matrix (World n m p) _ ℝ) :=
    ⟨hn, fun u => by rw [graph_mass]; split <;> norm_num⟩
  have hf (u : World n m p) (d : Pattern n k) : 0 ≤ r.flips L u d := by
    unfold Rates.flips
    split
    · exact le_rfl
    · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => ?_
      split
      · exact div_nonneg (r.mutNonneg _) h.1.le
      · exact le_rfl
  have hdiag (u : World n m p) : 2 * ∑ d, r.flips L u d ≤ r.graph L last u u := by
    rw [flip_mass]
    cases h' : terminal u with
    | true => simpa using hn u u
    | false =>
      simp only [Rates.graph, Matrix.of_apply, h', Bool.false_eq_true, ite_false, ite_true]
      exact (hcost u).trans (le_add_of_nonneg_right (div_nonneg (flow_nonneg _ _ _) h.1.le))
  exact ⟨⟨r.graph L last, r.flips L, hs, hf, hdiag⟩, rfl, rfl⟩

/-- `thm:process` A finite interval ends in a deterministic population relabelling. -/
theorem build_epoch {L : ℝ} (h : r.Budget n L) (d : Duration) (φ : Fin p → Fin p) :
    ∃ e : Epoch (World n m p) n k, r.matches L false e.chain ∧ e.duration = d ∧
      ∀ u, (e.relabel u).val = u.val.relabel φ := by
  obtain ⟨c, hc⟩ := build_chain r h false
  have hm (u : World n m p) : ∑ v, c.graph u v = 1 := by
    rw [hc.1, graph_mass]; simp
  exact ⟨⟨c, hm, d, fun u => ⟨u.val.relabel φ, (valid_boundary u.property φ).1⟩⟩,
    hc, rfl, fun _ => rfl⟩

/-- `thm:process` Positive pair rates supply a rank decrease in the ancestral population. -/
theorem build_root {L : ℝ} (h : r.Budget n L) (hp : ∀ i j, 0 < r.coal i j) :
    ∃ z : Root (World n m p) (Clades n m) n k, r.matches L true z.chain ∧
      z.terminal = terminal ∧ ∀ u, z.mark u = u.val.recorded := by
  obtain ⟨c, hc⟩ := build_chain r h true
  have hm (u : World n m p) : ∑ v, c.graph u v = if terminal u then 0 else 1 := by
    rw [hc.1, graph_mass]; simp
  have hprog (u : World n m p) (ht : terminal u = false) :
      ∃ v, 0 < c.graph u v ∧ v.val.chromosomes.card < u.val.chromosomes.card := by
    have hsize : 1 < u.val.chromosomes.card := by simpa [terminal] using ht
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hsize
    have htarg := valid_merge u.property ha hb hab
    let v : World n m p := ⟨u.val.merge a b, htarg.1⟩
    have hflow : 0 < r.flow u v := by
      let ev := Event.coal a b
      have hmem : accepts u v ev := ⟨⟨ha,hb,hab⟩,rfl⟩
      have hpos : 0 < r.intensity ev := half_pos (hp _ _)
      unfold Rates.flow
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun w =>
        if accepts u v w then r.intensity w else 0) ?_ (Finset.mem_univ ev))
      · rw [ite_eq_left hmem]; exact hpos
      · intro w _
        split
        · exact intensity_nonneg _ _
        · exact le_rfl
    have hne : u ≠ v := fun e => (ne_of_lt htarg.2.1)
      (congrArg (fun x : World n m p => x.val.chromosomes.card) e.symm)
    refine ⟨v, ?_, htarg.2.1⟩
    rw [hc.1]
    simpa [Rates.graph, ht, hne] using div_pos hflow h.1
  exact ⟨⟨c, terminal, fun u => u.val.recorded, hm, fun u => u.val.chromosomes.card, hprog⟩,
    hc, rfl, fun _ => rfl⟩

lemma terminal_all (u : World n m p) (ht : terminal u) {b : Chromosome n m p}
    (hb : b ∈ u.val.chromosomes) (l : Loci m) :
    b.descendants l = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro i
  obtain ⟨a, ha, hi⟩ := (u.property.2 l i).exists
  rw [Finset.card_le_one.mp (of_decide_eq_true ht) b hb a ha]
  exact hi

lemma terminal_zero (u : World n m p) (ht : terminal u)
    (a : Mask n k) (ha : evenMask a) :
    killRate r.locus r.mutation a u.val = 0 := by
  unfold killRate
  rw [mul_eq_zero]
  right
  exact Finset.sum_eq_zero fun j _ => by
    rw [mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun b hb => by
      rw [terminal_all u ht hb, Finset.univ_inter, ha j]; simp

/-- `lem:characters` A simultaneous flip of a descendant block contributes its parity. -/
theorem mutation_char (j : Fin k) (s : Finset (Samples n)) (a : Mask n k) :
    1 - character a (mutationMark j s) =
      2 * (if (s ∩ a j).card % 2 = 1 then 1 else 0) := by
  unfold character
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · have e (i : Samples n) : sign (mutationMark j s j i) =
        if i ∈ s then sign true else 1 := by
      by_cases h : i ∈ s <;> simp [mutationMark, h, sign]
    simp only [e]
    rw [signOverlap]
    split <;> norm_num [sign]
  · intro l _ h
    simp [mutationMark, sign, h]

lemma mutation_sum (L : ℝ) (u : World n m p) (a : Mask n k) (ha : evenMask a) :
    ∑ d, r.flips L u d * (1 - character a d) = killRate r.locus r.mutation a u.val / L := by
  cases h : terminal u with
  | true => simp [Rates.flips, h, terminal_zero r u h a ha]
  | false =>
    simp only [Rates.flips, h, Bool.false_eq_true, ite_false, Finset.sum_mul]
    rw [Finset.sum_comm, killRate, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', mutation_char]
    ring

/-- `thm:process` On nonterminal rows the signed step uniformizes the killed generator. -/
theorem marked_generator {L : ℝ} {last : Bool} {c : Chain (World n m p) n k}
    (hc : r.matches L last c) (a : Mask n k) (ha : evenMask a)
    (u v : World n m p) :
    c.spectral a u v =
      if terminal u && last then 0 else
        (1 + L⁻¹ • (r.generator - Matrix.diagonal
          (fun z : World n m p => killRate r.locus r.mutation a z.val)) :
            Matrix (World n m p) (World n m p) ℝ) u v := by
  rw [spectral_formula, hc.1, hc.2, mutation_sum _ _ _ _ ha, Rates.graph, Rates.generator,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  cases h : terminal u with
  | true =>
    rw [terminal_zero r u h a ha]
    cases last <;> simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_and, Matrix.one_apply]
    split <;> ring

end LinkedConcordance
