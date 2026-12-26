module
public import FastMulRFSCritical.Deviations
public import FastMulRFSCritical.Fluctuation

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical
open LL

variable {Ω T : Type} [Fintype Ω]

lemma finitely_many (μ : Law Ω) (s : Finset T) (p : T → List Ω → Prop)
    (h : ∀ r ∈ s, Tendsto (fun n => chance μ n (p r)) atTop (𝓝 0)) :
    Tendsto (fun n => chance μ n (fun xs => ∃ r ∈ s, p r xs)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, chance, ind, ↓reduceIte, LL.const]
    exact tendsto_const_nhds
  | @insert r s hr ih =>
    have g := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    have f := h r (Finset.mem_insert_self _ _)
    have eq (xs : List Ω) :
        (∃ t ∈ insert r s, p t xs) ↔ p r xs ∨ ∃ t ∈ s, p t xs := by
      simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
    simp_rw [eq]
    apply squeeze_zero (fun n => (valid μ n _).1) (fun n => LL.union μ n _ _)
    simpa only [add_zero] using f.add g

theorem strictConsistency {Ω T : Type} [Fintype Ω] [Fintype T]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t : T) (w : Ω → Prop)
    (avail : Available u select t w) (hw : 0 < avg μ (fun x => ind (w x)))
    (h : ∀ r, r ≠ t → 0 < meanGap μ u t r) :
    Consistent μ select t := by
  classical
  let s := Finset.univ.erase t
  let p (r : T) := fun xs => total (fun x => u t x - u r x) xs ≤ 0
  have f := finitely_many μ s p (fun r hr =>
    reversalVanishes μ _ (h r (Finset.mem_erase.mp hr).1))
  have weak (xs : List Ω) (e : ¬ select xs = t) :
      (∃ r ∈ s, p r xs) ∨ ¬ ∃ x ∈ xs, w x := by
    apply (gap_weak u select (select xs) t w avail xs rfl).imp_left
    exact fun h' => ⟨select xs, Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩,h'⟩
  have g : Tendsto (fun n => chance μ n (fun xs => ¬ select xs = t)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (valid μ n _).1)
      (fun n => (prob_imp μ n weak).trans (LL.union μ n _ _))
    simpa only [add_zero] using f.add (absence_vanishes μ w hw)
  have eq (n : ℕ) : chance μ n (fun xs => select xs = t) =
      1 - chance μ n (fun xs => ¬ select xs = t) :=
    eq_sub_of_add_eq (complement μ n _)
  unfold Consistent
  simp_rw [eq]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub g

theorem tieObstruction {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (hw : 0 < avg μ (fun x => ind (w x)))
    (tie : meanGap μ u r t = 0)
    (hv : 0 < avg μ (fun x => (u r x - u t x)^2)) :
    ¬ Consistent μ select t := by
  intro cons
  let f := fun x => u r x - u t x
  obtain ⟨c,hc,h⟩ := fluctuations μ f tie hv
  have lim : Tendsto (fun n => chance μ n (fun xs => ¬ select xs = t)) atTop (𝓝 0) := by
    have e (n : ℕ) : chance μ n (fun xs => ¬ select xs = t) =
        1 - chance μ n (fun xs => select xs = t) :=
      eq_sub_of_add_eq' (complement μ n _)
    simp_rw [e]
    unfold Consistent at cons
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub cons
  have aux (xs : List Ω) (e : 0 < total f xs) :
      (¬ select xs = t) ∨ ¬ ∃ x ∈ xs, w x := by
    by_cases a : select xs = t
    · exact Or.inr ((gap_weak u select t r w avail xs a).resolve_left (not_le_of_gt e))
    exact Or.inl a
  have le := (lim.add (absence_vanishes μ w hw)).eventually
    (gt_mem_nhds (show (0:ℝ)+0 < c by simpa))
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and le).exists
  exact (not_le_of_gt he) ((h n hn).trans
    ((prob_imp μ n aux).trans (LL.union μ n _ _)))

end FastMulRFSCritical
