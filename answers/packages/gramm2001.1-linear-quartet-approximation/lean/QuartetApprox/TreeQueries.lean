module
public import QuartetApprox.MinCutLoss
@[expose] public section
namespace QuartetApprox

def pairClade (t : Tree Nat) (q : Request Nat) : Prop :=
  ∃ e∈edgeNames t, q.close₁∈e ∧ q.close₂∈e ∧ q.far∉e

theorem pairClade_missing_first (t : Tree Nat) (q : Request Nat) (missing : q.close₁∉labels t) :
    ¬pairClade t q := by
  rintro ⟨e,he,hfirst,_,_⟩
  exact missing (by simpa using edgeName_subset t e he hfirst)

theorem pairClade_missing_second (t : Tree Nat) (q : Request Nat) (missing : q.close₂∉labels t) :
    ¬pairClade t q := by
  rintro ⟨e,he,_,hsecond,_⟩
  exact missing (by simpa using edgeName_subset t e he hsecond)

theorem pairClade_fork (l r : Tree Nat) (q : Request Nat) (far : q.far∈labels (.fork l r)) :
    pairClade (.fork l r) q ↔ pairClade l q ∨ pairClade r q := by
  constructor
  · rintro ⟨e,he,h₁,h₂,h₃⟩
    rcases List.mem_cons.mp he with hroot | hchild
    · have hfar : q.far∈clade (.fork l r) := (mem_clade q.far _).mpr far
      exact False.elim (h₃ (hroot.symm ▸ hfar))
    · rcases List.mem_append.mp hchild with hl | hr
      · exact Or.inl ⟨e,hl,h₁,h₂,h₃⟩
      · exact Or.inr ⟨e,hr,h₁,h₂,h₃⟩
  · rintro (⟨e,he,h₁,h₂,h₃⟩ | ⟨e,he,h₁,h₂,h₃⟩)
    · exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_left _ he),h₁,h₂,h₃⟩
    · exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ he),h₁,h₂,h₃⟩

/-- Rooted-query evaluation can test actual subtree leaf sets: the close pair
is displayed exactly when some real subtree contains it and excludes the far leaf. -/
theorem request_clade_iff (t : Tree Nat) (q : Request Nat)
    (unique : (labels t).Nodup) (proper : [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ x∈[q.close₁,q.close₂,q.far], x∈labels t) :
    summarize (queryColor q) t=.resolved 2 ↔ pairClade t q := by
  induction t with
  | tip x =>
    have hlen := proper.length_le_of_subset cover
    simp only [labels,List.length_cons,List.length_nil] at hlen
    omega
  | fork l r ihl ihr =>
    have hd := List.disjoint_of_nodup_append unique
    have hright (x : Nat) (hx : x∈labels (.fork l r)) : x∈labels r ↔ x∉labels l := by
      constructor
      · intro hr hl
        exact (List.disjoint_iff_ne.mp hd x hl x hr) rfl
      · intro hn
        exact (List.mem_append.mp hx).resolve_left hn
    have hr₁ := hright q.close₁ (cover _ (by simp))
    have hr₂ := hright q.close₂ (cover _ (by simp))
    have hr₃ := hright q.far (cover _ (by simp))
    have hfar : q.far∈labels (.fork l r) := cover _ (by simp)
    by_cases h₁ : q.close₁∈labels l <;> by_cases h₂ : q.close₂∈labels l <;> by_cases h₃ : q.far∈labels l
    · have hz := MinCut.summary_away r q (by simpa [hr₁] using h₁) (by simpa [hr₂] using h₂)
        (by simpa [hr₃] using h₃)
      have hnoR := pairClade_missing_first r q (by simpa [hr₁] using h₁)
      rw [summarize,hz,combine_empty_right,pairClade_fork l r q hfar]
      simpa only [hnoR,or_false] using ihl unique.of_append_left (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    · have hsL := MinCut.summary_pair l q unique.of_append_left proper h₁ h₂ h₃
      have hsR := MinCut.summary_far r q unique.of_append_right (by simpa [hr₁] using h₁)
        (by simpa [hr₂] using h₂) (hr₃.mpr h₃)
      have satisfied : summarize (queryColor q) (.fork l r)=.resolved 2 := by simp only [summarize,hsL,hsR,combine]
      have witness : pairClade (.fork l r) q :=
        ⟨clade l,List.mem_cons_of_mem _ (List.mem_append_left _ (clade_mem_edgeNames l)),
          by simpa using h₁,by simpa using h₂,by simpa using h₃⟩
      exact ⟨fun _ => witness,fun _ => satisfied⟩
    all_goals try
      have hsep : MinCut.separates (labels l).toFinset q.close₁ q.close₂ := by simp [MinCut.separates,h₁,h₂]
      have hs := MinCut.root_cut_request l r q (cover _ (by simp)) (cover _ (by simp)) hsep
      have noL : ¬pairClade l q := by first
        | exact pairClade_missing_first l q h₁
        | exact pairClade_missing_second l q h₂
      have noR : ¬pairClade r q := by first
        | exact pairClade_missing_first r q (by simpa [hr₁] using h₁)
        | exact pairClade_missing_second r q (by simpa [hr₂] using h₂)
      have hnone : ¬pairClade (.fork l r) q := by
        rw [pairClade_fork l r q hfar]
        exact not_or.mpr ⟨noL,noR⟩
      exact iff_of_false hs hnone
    · have hsL := MinCut.summary_far l q unique.of_append_left h₁ h₂ h₃
      have hsR := MinCut.summary_pair r q unique.of_append_right proper (hr₁.mpr h₁) (hr₂.mpr h₂)
        (by simpa [hr₃] using h₃)
      have satisfied : summarize (queryColor q) (.fork l r)=.resolved 2 := by simp only [summarize,hsL,hsR,combine]
      have witness : pairClade (.fork l r) q :=
        ⟨clade r,List.mem_cons_of_mem _ (List.mem_append_right _ (clade_mem_edgeNames r)),
          by simpa [hr₁] using h₁,by simpa [hr₂] using h₂,by simpa [hr₃] using h₃⟩
      exact ⟨fun _ => witness,fun _ => satisfied⟩
    · have hz := MinCut.summary_away l q h₁ h₂ h₃
      have hnoL := pairClade_missing_first l q h₁
      rw [summarize,hz,combine_empty_left,pairClade_fork l r q hfar]
      simpa only [hnoL,false_or] using ihr unique.of_append_right (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hr₁.mpr h₁
        · exact hr₂.mpr h₂
        · exact hr₃.mpr h₃)

end QuartetApprox
