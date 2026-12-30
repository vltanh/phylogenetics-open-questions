module

public import BiconvexInput.SiteDefs
public import BiconvexInput.Queries

@[expose] public section
namespace BiconvexInput

theorem separate_sites {L R : Type*} (E : BiGraph L R) (d : Option (L × R)) :
    (∀ x, ∃ a, sites E d a x) ∧ Function.Injective (fun x => fun a => sites E d a x) := by
  constructor
  · rintro (x|y)
    · exact ⟨.inl (.inl x),rfl⟩
    · exact ⟨.inl (.inr y),rfl⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Eq.mp (congrFun h.symm (.inl (.inl y))) rfl)
    · exact False.elim (Eq.mp (congrFun h.symm (.inl (.inr y))) rfl)
    · exact False.elim (Eq.mp (congrFun h (.inl (.inr x))) rfl)
    · exact congrArg Sum.inr (Eq.mp (congrFun h.symm (.inl (.inr y))) rfl)

theorem cross_conflict {L R : Type*} (E : BiGraph L R) (d : Option (L × R))
    (active : ∀ x, ∃ y, E x y) (fresh : ∀ x y, d = some (x,y) → ¬ E x y) (x : L) (y : R) :
    conflict (sites E d) (.inl x) (.inr y) ↔ includePair E d x y := by
  constructor
  · rintro ⟨⟨(a|a)|c,h,g⟩,_⟩
    · exact Or.inr (by change x = a at h; subst a; exact g)
    · contradiction
    · have p : x = c.val.1 := h
      have q : y = c.val.2 := g
      exact Or.inl (by rw [p,q];exact c.property)
  · intro h
    refine ⟨?_,?_,⟨.inl (.inr y),not_false,rfl⟩⟩
    · rcases h with p|p
      · exact ⟨.inr ⟨(x,y),p⟩,rfl,rfl⟩
      · exact ⟨.inl (.inl x),rfl,p⟩
    · by_cases g : d = some (x,y)
      · obtain ⟨z,p⟩ := active x
        have neq : y ≠ z := by rintro rfl;exact fresh x _ g p
        exact ⟨.inr ⟨(x,z),p⟩,rfl,neq⟩
      · exact ⟨.inl (.inl x),rfl,g⟩

private lemma no_pair {A V : Type*} {M : A → V → Prop} {x y : V}
    (h : ∀ a, M a x → M a y → x = y) : ¬ conflict M x y := by
  rintro ⟨⟨a,p,q⟩,⟨b,u,v⟩,_⟩
  exact v (h a p q ▸ u)

theorem conflict_graph {L R : Type*} (E : BiGraph L R) (d : Option (L × R))
    (active : ∀ x, ∃ y, E x y) (fresh : ∀ x y, d = some (x,y) → ¬ E x y)
    (x y : L ⊕ R) : conflict (sites E d) x y ↔ Adj (includePair E d) x y := by
  cases x <;> cases y
  · apply iff_false_intro
    apply no_pair
    rintro ((a|b)|c) p q <;> simp only [sites] at p q <;> grind
  · exact cross_conflict E d active fresh _ _
  · rw [show Adj (includePair E d) _ _ = includePair E d _ _ from rfl]
    rw [← cross_conflict E d active fresh]
    simp only [conflict,and_comm]
  · apply iff_false_intro
    apply no_pair
    rintro ((a|b)|c) p q <;> simp only [sites] at p q <;> grind

theorem site_injective {L R : Type*} (E : BiGraph L R) : Function.Injective (siteCell E) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  simpa [siteCell] using eq

theorem site_change {L R I : Type*} (E : BiGraph L R) (c : I → L × R) :
    OneChange (siteOracle E none) (fun i => siteOracle E (some (c i))) (siteCell E ∘ c) := by
  rintro i ⟨(x|y)|e,a|b⟩ h <;> apply decide_eq_decide.mpr
  all_goals first | rfl | simp [sites]
  intro eq
  exact h (by simp [siteCell,eq])

theorem sequence_deterministic {L R I Out : Type*} [Fintype I] [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (c : I → L × R) (hc : Function.Injective c)
    (D : QueryTree (Records E × (L ⊕ R)) Out)
    (diff : ∀ i, D.eval (siteOracle E none) ≠ D.eval (siteOracle E (some (c i)))) :
    Fintype.card I ≤ (D.transcript (siteOracle E none)).length := by
  exact deterministic_query_bound D _ _ _ ((site_injective E).comp hc) (site_change E c) diff

theorem sequence_randomized {L R I S Out : Type*} [Fintype I] [Fintype S]
    [DecidableEq L] [DecidableEq R] (E : BiGraph L R) (c : I → L × R)
    (hc : Function.Injective c) (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (D : S → QueryTree (Records E × (L ⊕ R)) Out)
    (a b : Out) (ne : a ≠ b) (ε : ℝ)
    (h : error weight D (siteOracle E none) a ≤ ε)
    (g : ∀ i, error weight D (siteOracle E (some (c i))) b ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight D (siteOracle E none) := by
  exact randomized_query_bound weight hw hsum D _ _ _ ((site_injective E).comp hc)
    (site_change E c) a (fun _ => b) (fun _ => ne) ε h g

end BiconvexInput
