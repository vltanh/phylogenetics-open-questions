module
public import RatioObstruction.Clone

public section
namespace RatioObstruction
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem boolean_separation : ∀ a b c d e f g h u v : Bool,
    a ≠ b → c ≠ d → e = f → g = h → e ≠ g →
    ¬(a = u ∧ e = v) → ¬(b = u ∧ f = v) →
    ¬(c = u ∧ g = v) → ¬(d = u ∧ h = v) → False := by
  decide

/-- A violated quartet cannot be restored by any compatible added split. -/
theorem incompatible_display {α : Type*} (c d : α → Bool) (q : Quartet α)
    (hv : Violates c q) (hs : Satisfies d q) (hc : Compatible c d) : False := by
  rcases hc with ⟨u,v,h⟩
  exact boolean_separation (c q.a) (c q.b) (c q.c) (c q.d)
    (d q.a) (d q.b) (d q.c) (d q.d) u v
    hv.1 hv.2 hs.1 hs.2.1 hs.2.2 (h q.a) (h q.b) (h q.c) (h q.d)

lemma partition_compatible {α ι : Type*} [DecidableEq ι] (g : α → ι) (i j : ι) :
    Compatible (fun x => decide (g x = i)) (fun x => decide (g x = j)) := by
  by_cases hij : i = j
  · subst j
    refine ⟨false,true,?_⟩
    intro x h
    have : (false:Bool) = true := h.1.symm.trans h.2
    cases this
  · refine ⟨true,true,?_⟩
    intro x h
    have hi : g x = i := of_decide_eq_true h.1
    have hj : g x = j := of_decide_eq_true h.2
    exact hij (hi.symm.trans hj)

/-- The three central branches 03, 14, 25 explicitly certify compatibility. -/
theorem compatible_family (t a b : ℕ) :
    CompatibleSystem (@sourceSplit t a b) ∧
    ∀ r : Record t a b, Displays sourceSplit (input r) := by
  constructor
  · intro i j
    exact partition_compatible sourceGroup i j
  · intro r
    rcases r with ⟨i,u,w⟩ | (⟨i,u,z⟩ | ⟨i,v,z⟩)
    · refine ⟨1,?_⟩
      simp [Satisfies,input,sourceSplit,sourceGroup,x0,x1,x2,x3,x4,x5]
    · refine ⟨2,?_⟩
      simp [Satisfies,input,sourceSplit,sourceGroup,x0,x1,x2,x3,x4,x5]
    · refine ⟨0,?_⟩
      simp [Satisfies,input,sourceSplit,sourceGroup,x0,x1,x2,x3,x4,x5]

lemma taxa_count (t a b : ℕ) : Fintype.card (Taxon t a b) = t+1+2*a+2*b := by
  simp only [Taxon,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

lemma input_count (t a b : ℕ) : Fintype.card (Record t a b) = t*a*(a+2*b) := by
  simp only [Record,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

/-- The three families have different class supports; within one, the three indices are recoverable. -/
theorem thin_family (t a b : ℕ) : @Thin t a b := by
  intro r s h
  have ha : (input r).a ∈ support (input s) := by rw [← h]; simp [support]
  have hb : (input r).b ∈ support (input s) := by rw [← h]; simp [support]
  have hc : (input r).c ∈ support (input s) := by rw [← h]; simp [support]
  have hd : (input r).d ∈ support (input s) := by rw [← h]; simp [support]
  rcases r with ⟨i,u,w⟩ | (⟨i,u,z⟩ | ⟨i,v,z⟩) <;>
    rcases s with ⟨j,u',w'⟩ | (⟨j,u',z'⟩ | ⟨j,v',z'⟩) <;>
    simp [input,support,x0,x1,x2,x3,x4,x5] at ha hb hc hd <;>
    subst_vars <;> rfl

theorem active_family {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    @AllActive t a b := by
  let i0 : Fin t := ⟨0,ht⟩
  let u0 : Fin a := ⟨0,ha⟩
  let v0 : Fin b := ⟨0,hb⟩
  intro x
  rcases x with i | x
  · exact ⟨.inl (i,u0,v0),by simp [input,support,x0]⟩
  rcases x with x | x
  · cases x
    exact ⟨.inl (i0,u0,v0),by simp [input,support,x1]⟩
  rcases x with u | x
  · exact ⟨.inl (i0,u,v0),by simp [input,support,x2]⟩
  rcases x with v | x
  · exact ⟨.inr (.inr (i0,v,u0)),by simp [input,support,x3]⟩
  rcases x with w | z
  · exact ⟨.inl (i0,u0,w),by simp [input,support,x4]⟩
  · exact ⟨.inr (.inl (i0,u0,z)),by simp [input,support,x5]⟩

lemma source_agreement (t a b : ℕ) :
    agreement (@sourceSplit t a b) = t*a*(a+2*b) := by
  classical
  have hd := (compatible_family t a b).2
  simp [agreement,hd,input_count]
  ring

/-- Any completion retaining the target split has the same exact score. -/
theorem forced_agreement {t a b : ℕ} {E : Type*} (S : E → Taxon t a b → Bool)
    (hS : CompatibleSystem S) (he : ∃ e, S e = target) : agreement S = 2*t*a*b := by
  classical
  rcases he with ⟨e,he⟩
  have h0 (i : Fin t) (u : Fin a) (w : Fin b) :
      Displays S (input (.inl (i,u,w))) := by
    refine ⟨e,?_⟩
    simp [he,Satisfies,input,target,x0,x1,x2,x3,x4,x5]
  have h1 (i : Fin t) (u z : Fin a) :
      ¬ Displays S (input (.inr (.inl (i,u,z)))) := by
    rintro ⟨f,hf⟩
    have hv : Violates (S e) (input (.inr (.inl (i,u,z)))) := by
      simp [he,Violates,input,target,x0,x1,x2,x3,x4,x5]
    exact incompatible_display (S e) (S f) _ hv hf (hS e f)
  have h2 (i : Fin t) (v : Fin b) (z : Fin a) :
      Displays S (input (.inr (.inr (i,v,z)))) := by
    refine ⟨e,?_⟩
    simp [he,Satisfies,input,target,x0,x1,x2,x3,x4,x5]
  simp only [agreement,Record,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [h0,h1,h2]
  ring

/-- Concrete compatibility, cardinality, thinness, activity, and forced loss for all n≥6. -/
theorem every_order (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (Taxon (n-5) 1 1) = n ∧
    Fintype.card (Record (n-5) 1 1) = 3*(n-5) ∧
    @Thin (n-5) 1 1 ∧ @AllActive (n-5) 1 1 ∧
    agreement (@sourceSplit (n-5) 1 1) = 3*(n-5) ∧
    (∀ c : Taxon (n-5) 1 1 → Bool, Nontrivial c →
      actualGood c / actualBad c ≤ 5 ∧
      (actualGood c / actualBad c = 5 ↔ IsTarget c)) ∧
    (∀ (E : Type) (S : E → Taxon (n-5) 1 1 → Bool),
      CompatibleSystem S → (∃ e, S e = target) → agreement S = 2*(n-5)) := by
  have ht : 0 < n-5 := by omega
  refine ⟨?_,?_,thin_family _ _ _,active_family ht (by omega) (by omega),?_,?_,?_⟩
  · rw [taxa_count]; omega
  · rw [input_count]; ring
  · rw [source_agreement]; ring
  · intro c hc
    simpa [show (4 : ℝ) + 1 = 5 by norm_num] using unique_ratio ht (by omega : 0 < (1:ℕ)) (by omega : 0 < (1:ℕ))
      (by norm_num) c hc
  · intro E S hS he
    simpa using forced_agreement S hS he

end RatioObstruction
