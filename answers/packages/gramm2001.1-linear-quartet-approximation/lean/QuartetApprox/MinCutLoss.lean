module
public import QuartetApprox.MinCutBasics
public import QuartetApprox.Extension
@[expose] public section
namespace QuartetApprox.MinCut

/-- A recursive subproblem keeps exactly the requests with all three labels inside. -/
def within (A : Finset Nat) (q : Request Nat) : Prop :=
  q.close₁ ∈ A ∧ q.close₂ ∈ A ∧ q.far ∈ A

instance (A : Finset Nat) (q : Request Nat) : Decidable (within A q) :=
  inferInstanceAs (Decidable (q.close₁ ∈ A ∧ q.close₂ ∈ A ∧ q.far ∈ A))

def restrictRequests (A : Finset Nat) (requests : List (Request Nat)) : List (Request Nat) :=
  requests.filter (fun q => decide (within A q))

/-- A subtree disjoint from a request contributes the empty fragment. -/
theorem summary_away (t : Tree Nat) (q : Request Nat)
    (h₁ : q.close₁ ∉ labels t) (h₂ : q.close₂ ∉ labels t) (h₃ : q.far ∉ labels t) :
    summarize (queryColor q) t = .empty := by
  apply summarize_all_empty
  exact queryColor_empty_of q (fun x => x ∈ labels t) ⟨h₁,h₂,h₃⟩

theorem summary_pair (t : Tree Nat) (q : Request Nat)
    (unique : (labels t).Nodup) (proper : [q.close₁,q.close₂,q.far].Nodup)
    (h₁ : q.close₁ ∈ labels t) (h₂ : q.close₂ ∈ labels t) (h₃ : q.far ∉ labels t) :
    summarize (queryColor q) t = .pair 0 1 := by
  have hne : q.close₁ ≠ q.close₂ := by
    intro h
    rw [h] at proper
    simp at proper
  have hs := two_selected_summary t (queryColor q) unique q.close₁ q.close₂
    (by simpa using h₁) (by simpa using h₂) hne (by
      intro y hy hy₁ hy₂
      have hy₃ : y ≠ q.far := by intro h; subst y; exact h₃ hy
      simp [queryColor,hy₁,hy₂,hy₃])
  simpa [queryColor,Ne.symm hne,combine] using hs

theorem summary_far (t : Tree Nat) (q : Request Nat) (unique : (labels t).Nodup)
    (h₁ : q.close₁ ∉ labels t) (h₂ : q.close₂ ∉ labels t) (h₃ : q.far ∈ labels t) :
    summarize (queryColor q) t = .one 2 := by
  have hne₁ : q.far ≠ q.close₁ := by intro h; rw [h] at h₃; exact h₁ h₃
  have hne₂ : q.far ≠ q.close₂ := by intro h; rw [h] at h₃; exact h₂ h₃
  have hs := summarize_unique_label t (queryColor q) unique q.far h₃ (by
    intro y hy hy₃
    have hy₁ : y ≠ q.close₁ := by intro h; subst y; exact h₁ hy
    have hy₂ : y ≠ q.close₂ := by intro h; subst y; exact h₂ hy
    simp [queryColor,hy₁,hy₂,hy₃])
  simpa [queryColor,hne₁,hne₂] using hs

/-- Exact routing of one request: its first split either cuts the preferred pair,
satisfies the request, or leaves all its labels in one recursive subproblem. -/
theorem fork_loss_one (l r : Tree Nat) (q : Request Nat)
    (unique : (labels (.fork l r)).Nodup) (proper : [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ x ∈ [q.close₁,q.close₂,q.far], x ∈ labels (.fork l r)) :
    tripleLoss (.fork l r) [q] = cutCost [q] (labels l).toFinset +
      (if within (labels l).toFinset q then tripleLoss l [q] else 0) +
      (if within (labels r).toFinset q then tripleLoss r [q] else 0) := by
  have hd := List.disjoint_of_nodup_append unique
  have hright (x : Nat) (hx : x ∈ labels (.fork l r)) :
      x ∈ labels r ↔ x ∉ labels l := by
    constructor
    · intro hr hl
      exact (List.disjoint_iff_ne.mp hd x hl x hr) rfl
    · intro hn
      exact (List.mem_append.mp hx).resolve_left hn
  have hr₁ := hright q.close₁ (cover _ (by simp))
  have hr₂ := hright q.close₂ (cover _ (by simp))
  have hr₃ := hright q.far (cover _ (by simp))
  by_cases h₁ : q.close₁ ∈ labels l <;> by_cases h₂ : q.close₂ ∈ labels l <;>
    by_cases h₃ : q.far ∈ labels l
  · have hz := summary_away r q (by simpa [hr₁] using h₁) (by simpa [hr₂] using h₂)
        (by simpa [hr₃] using h₃)
    have he : combine (summarize (queryColor q) l) .empty=summarize (queryColor q) l := by
      cases summarize (queryColor q) l <;> rfl
    simp [tripleLoss_one,summarize,hz,he,cutCost,separates,within,h₁,h₂,h₃,hr₁,hr₂,hr₃]
  · have hs₁ := summary_pair l q unique.of_append_left proper h₁ h₂ h₃
    have hs₂ := summary_far r q unique.of_append_right (by simpa [hr₁] using h₁)
      (by simpa [hr₂] using h₂) (hr₃.mpr h₃)
    simp [tripleLoss_one,summarize,hs₁,hs₂,combine,cutCost,separates,within,h₁,h₂,h₃,hr₁,hr₂,hr₃]
  all_goals try
    have hsep : separates (labels l).toFinset q.close₁ q.close₂ := by
      simp [separates,h₁,h₂]
    have hs := root_cut_request l r q (cover _ (by simp)) (cover _ (by simp)) hsep
    simp [tripleLoss_one,hs,cutCost,separates,within,h₁,h₂,h₃,hr₁,hr₂,hr₃]
  · have hs₁ := summary_far l q unique.of_append_left h₁ h₂ h₃
    have hs₂ := summary_pair r q unique.of_append_right proper (hr₁.mpr h₁) (hr₂.mpr h₂)
      (by simpa [hr₃] using h₃)
    simp [tripleLoss_one,summarize,hs₁,hs₂,combine,cutCost,separates,within,h₁,h₂,h₃,hr₁,hr₂,hr₃]
  · have hz := summary_away l q h₁ h₂ h₃
    simp [tripleLoss_one,summarize,hz,combine,cutCost,separates,within,h₁,h₂,h₃,hr₁,hr₂,hr₃]

/-- The exact weighted recursive loss identity for all proper covered requests. -/
theorem fork_loss (l r : Tree Nat) (requests : List (Request Nat))
    (unique : (labels (.fork l r)).Nodup)
    (proper : ∀ q ∈ requests, [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ q ∈ requests, ∀ x ∈ [q.close₁,q.close₂,q.far], x ∈ labels (.fork l r)) :
    tripleLoss (.fork l r) requests = cutCost requests (labels l).toFinset +
      tripleLoss l (restrictRequests (labels l).toFinset requests) +
      tripleLoss r (restrictRequests (labels r).toFinset requests) := by
  induction requests with
  | nil => simp [tripleLoss,cutCost,restrictRequests]
  | cons q rs ih =>
    have hhead := fork_loss_one l r q unique (proper q (by simp)) (cover q (by simp))
    have htail := ih (fun p hp => proper p (List.mem_cons_of_mem q hp))
      (fun p hp => cover p (List.mem_cons_of_mem q hp))
    have total := congrArg₂ (fun a b : Nat => a+b) hhead htail
    have hcons (t : Tree Nat) (ss : List (Request Nat)) :
        tripleLoss t (q::ss)=(if summarize (queryColor q) t=.resolved 2 then 0 else q.weight)+tripleLoss t ss := by
      rw [show tripleLoss t (q::ss)=tripleLoss t [q]+tripleLoss t ss by simp [tripleLoss],tripleLoss_one]
    have hnil (t : Tree Nat) : tripleLoss t []=0 := by simp [tripleLoss]
    have hc (A : Finset Nat) (ss : List (Request Nat)) :
        cutCost (q::ss) A=(if separates A q.close₁ q.close₂ then q.weight else 0)+cutCost ss A := by simp [cutCost]
    have hcnil (A : Finset Nat) : cutCost [] A=0 := by simp [cutCost]
    by_cases hl : within (labels l).toFinset q <;>
      by_cases hr : within (labels r).toFinset q <;>
      simp [restrictRequests,hl,hr,hcons,hnil,hc,hcnil] at total ⊢ <;> omega

/-- Restricting an actual comparator preserves the loss of every retained request. -/
theorem restriction_loss (A : Finset Nat) (t u : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) t=some u) (requests : List (Request Nat)) :
    tripleLoss u (restrictRequests A requests)=tripleLoss t (restrictRequests A requests) := by
  have hsingle (q : Request Nat) (hq : within A q) : tripleLoss u [q]=tripleLoss t [q] := by
    rw [tripleLoss_one,tripleLoss_one]
    have hs : summarize (queryColor q) u=summarize (queryColor q) t := by
      apply prune_summary _ _ t u _ hp
      intro x _ hx
      have hnx : x∉A := by simpa using hx
      have hn₁ : x≠q.close₁ := by intro h; subst x; exact hnx hq.1
      have hn₂ : x≠q.close₂ := by intro h; subst x; exact hnx hq.2.1
      have hn₃ : x≠q.far := by intro h; subst x; exact hnx hq.2.2
      simp [queryColor,hn₁,hn₂,hn₃]
    rw [hs]
  induction requests with
  | nil => simp [restrictRequests,tripleLoss]
  | cons q rs ih =>
    by_cases hq : within A q
    · simp only [restrictRequests,List.filter_cons,decide_eq_true_eq,hq,ite_true] at ih ⊢
      have hadd (s : Tree Nat) (ss : List (Request Nat)) :
          tripleLoss s (q::ss)=(if summarize (queryColor q) s=.resolved 2 then 0 else q.weight)+tripleLoss s ss := by
        rw [show tripleLoss s (q::ss)=tripleLoss s [q]+tripleLoss s ss by simp [tripleLoss],tripleLoss_one]
      have hh := hsingle q hq
      simp only [tripleLoss_one] at hh
      rw [hadd,hadd,hh,ih]
    · simpa [restrictRequests,hq] using ih

/-- Disjoint recursive request lists cannot charge the same comparator error twice. -/
theorem disjoint_restriction_loss_le (A B : Finset Nat) (t : Tree Nat)
    (requests : List (Request Nat)) (apart : Disjoint A B) :
    tripleLoss t (restrictRequests A requests)+tripleLoss t (restrictRequests B requests) ≤
      tripleLoss t requests := by
  induction requests with
  | nil => simp [restrictRequests,tripleLoss]
  | cons q rs ih =>
    have hnot : ¬(within A q ∧ within B q) := by
      rintro ⟨ha,hb⟩
      exact Finset.disjoint_left.mp apart ha.1 hb.1
    by_cases ha : within A q <;> by_cases hb : within B q <;>
      simp [tripleLoss,restrictRequests,ha,hb] at ih ⊢ <;> simp_all only [not_true_eq_false,and_self] <;> omega

end QuartetApprox.MinCut
