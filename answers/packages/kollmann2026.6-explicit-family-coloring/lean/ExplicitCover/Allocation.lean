module

public import ExplicitCover.Defs

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {α β γ : Type} {k : ℕ} {C : Family}

def count [Fintype α] (p : α → Prop) : ℕ := Nat.card {a // p a}

def bag [Fintype α] (v : α → ℕ) (x : ℕ) : ℕ := count fun a => v a = x

section
variable [Fintype α] [Fintype β]

lemma count_sum (p : α → Prop) [DecidablePred p] :
    count p = ∑ a, if p a then 1 else 0 := by
  simp [count,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma count_plus (p : α ⊕ β → Prop) :
    count p = count (fun a => p (.inl a)) + count (fun b => p (.inr b)) := by
  simp only [count_sum,Fintype.sum_sum_type]

lemma count_congr (p q : α → Prop) (h : ∀ i, p i ↔ q i) : count p = count q :=
  congrArg count (funext fun i => propext (h i))

lemma count_le (p q : α → Prop) (h : ∀ i, p i → q i) : count p ≤ count q := by
  simp only [count,Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun i : {a // p a} => (⟨i.val,h i i.property⟩ : {a // q a}))
  exact fun _ _ e => Subtype.ext (congrArg (fun j : {a // q a} => j.val) e)

lemma bag_comp (e : α ≃ β) (v : β → ℕ) (x : ℕ) :
    bag (v ∘ e) x = bag v x := by
  simp only [bag,count_sum,Function.comp_apply]
  exact e.sum_comp fun i => if v i = x then 1 else 0

lemma bag_plus (v : α ⊕ β → ℕ) (x : ℕ) :
    bag v x = bag (fun a => v (.inl a)) x + bag (fun b => v (.inr b)) x :=
  count_plus _

lemma extend_inj [Fintype γ] (e : α → β) (he : Function.Injective e)
    (size : Fintype.card α + Fintype.card γ = Fintype.card β) :
    ∃ f : α ⊕ γ ≃ β, ∀ i, f (.inl i) = e i := by
  let p := fun b => b ∈ Set.range e
  let u : α ≃ {b // p b} := Equiv.ofInjective e he
  let v : γ ≃ {b // ¬ p b} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,← Fintype.card_congr u];omega)
  exact ⟨(Equiv.sumCongr u v).trans (Equiv.sumCompl p),fun _ => rfl⟩

lemma fill_jobs (p : α → ℕ → Prop) (v : β → ℕ)
    (size : Fintype.card α = Fintype.card β)
    (one : ∀ i x y, p i x → p i y → x = y)
    (need : ∀ x, count (fun i => p i x) ≤ bag v x) :
    ∃ f : α ≃ β, ∀ i x, p i x → v (f i) = x := by
  let assigned := fun i => ∃ x, p i x
  choose xi hx using (fun i : {i // assigned i} => i.property)
  have e (x : ℕ) : Nonempty ({i // p i x} ↪ {j // v j = x}) :=
    Function.Embedding.nonempty_of_card_le (by simpa [count,bag,Nat.card_eq_fintype_card] using need x)
  let pull (x : ℕ) := (e x).some
  let chooseAt (i : {i // assigned i}) := pull (xi i) ⟨i.val,hx i⟩
  let g := fun i => (chooseAt i).val
  have good (i) : v (g i) = xi i := (chooseAt i).property
  have inj : Function.Injective g := by
    intro i j he
    have eq : xi i = xi j := (good i).symm.trans ((congrArg v he).trans (good j))
    change (pull (xi i) ⟨i.val,hx i⟩).val = (pull (xi j) ⟨j.val,hx j⟩).val at he
    have aux (x y : ℕ) (h : x = y) (a : {i // p i x}) (b : {i // p i y})
        (e : (pull x a).val = (pull y b).val) : a.val = b.val := by
      subst y
      exact congrArg Subtype.val ((pull _).injective (Subtype.ext e))
    exact Subtype.ext (aux _ _ eq _ _ he)
  obtain ⟨f,hf⟩ := extend_inj (γ := {i // ¬assigned i}) g inj (by
    rw [← Fintype.card_sum,Fintype.card_congr (Equiv.sumCompl assigned),size])
  refine ⟨(Equiv.sumCompl assigned).symm.trans f,fun i x h => ?_⟩
  let j : {i // assigned i} := ⟨i,x,h⟩
  change v (f ((Equiv.sumCompl assigned).symm ((Equiv.sumCompl assigned) (.inl j)))) = _
  rw [Equiv.symm_apply_apply,hf,good]
  exact one _ _ _ (hx j) h

end

lemma job_size (h : C.card ≤ k) : Fintype.card (Job C k) = k := by
  simp only [Job,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  omega

lemma demand_le (C : Family) (x : ℕ) : demand C x ≤ C.card := by
  unfold demand
  exact (Fintype.card_subtype_le _).trans (Fintype.card_coe _).le

end
end Pairs

end ExplicitCover
