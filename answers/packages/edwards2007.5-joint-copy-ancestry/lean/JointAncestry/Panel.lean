module

public import JointAncestry.PanelDefs
public import JointAncestry.Laws
public import JointAncestry.ScheduleDefs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry
section
attribute [local instance 2500] Classical.propDecidable

theorem untouched_parent {I C : Type*} (v : I → I) (e : Events I C)
    (s : I × C) (h : untouched e s) : jointMap v e s = vertical v s := by
  simp [jointMap,h.2.2,parent,h.1,h.2.1,vertical]

theorem preserve_marker {I C : Type*} [Fintype I] [Fintype C] (k : C)
    (p : Law (I → I)) : keeps (marked k) (push p vertical) := by
  intro u hu x hx
  by_cases h : ∃ v : I → I, vertical v = u
  · obtain ⟨v,rfl⟩ := h
    exact ⟨(v x.1,x.2),hx,rfl⟩
  push Not at h
  simp [push,bind,atom,avg,h] at hu

theorem event_coverage {I C X : Type*} [Fintype I] [Fintype C] [Fintype X]
    (k : C) (p : Law (I → I)) (w : (I → I) → Law X)
    (e : (I → I) → X → Events I C) (c : ℝ)
    (h : ∀ (v : I → I) (s : I × C), s ∈ marked k → ∀ t ∈ marked k,
      c ≤ avg (w v) (fun z => if untouched (e v z) s ∧ untouched (e v z) t then 1 else 0)) :
    covers (marked k) c (push p vertical)
      (bind p (fun v => push (w v) (fun z => jointMap v (e v z)))) := by
  intro s hs t ht u
  let F := fun r : Routing (I × C) => if (r s,r t) = u then (1:ℝ) else 0
  change c * avg (push p vertical) F ≤
    avg (bind p (fun v => push (w v) (fun z => jointMap v (e v z)))) F
  rw [avg_push,avg_bind,← avg_scale]
  apply avg_mono
  intro v _
  rw [avg_push]
  by_cases he : (vertical v s,vertical v t) = u
  · rw [show F (vertical v) = 1 by simp [F,he],mul_one]
    apply le_trans (h v s hs t ht)
    apply avg_mono
    intro z _
    by_cases ok : untouched (e v z) s ∧ untouched (e v z) t
    · simp [F,ok,untouched_parent v _ _ ok.1,untouched_parent v _ _ ok.2,he]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ok)]
      unfold F
      split <;> norm_num
  · rw [show F (vertical v) = 0 by simp [F,he],mul_zero]
    apply Finset.sum_nonneg
    intro z _
    apply mul_nonneg ((w v).positive z)
    dsimp [F]
    split <;> norm_num

end

theorem extract_linked {S A : Type*} (i : A) (g : Panel S A) (u : Routing S)
    (b : A → S → Bool) :
    extract i (linked g u b) = transmit (extract i g) u (b i) := by
  funext s
  unfold extract linked transmit
  cases u s with
  | none => rfl
  | some x => simp [Option.map_map,Function.comp_def]

theorem marker_law {S A : Type*} [Fintype S] [Fintype A] (i : A) (p : Law (Panel S A))
    (m : Law (A → S → Bool)) (t : List (Law (Routing S))) (f : Genome S → ℝ) :
    avg (panelLaw p m t) (fun g => f (extract i g)) =
      avg (census (push p (extract i)) (push m (fun b => b i)) t) f := by
  induction t generalizing f with
  | nil => rw [panelLaw,census,avg_push]
  | cons r t ih =>
    rw [panelLaw,census,offspring,avg_bind,avg_bind,← ih]
    simp only [avg_push,avg_bind,extract_linked]


end JointAncestry
end
