module

public import RareLandscape.KernelBase

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable [Fintype S] [Fintype V]

lemma empty_mass (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ) (η : V → S) :
    stateMass P T M ∅ η = ∏ v : V, P.pi (η v) := by
  rw [← mul_prod_erase univ _ (mem_univ T.root)]
  unfold stateMass
  apply congrArg (P.pi (η T.root) * ·)
  apply prod_bij (fun e _ => e.2)
  · exact fun e he => mem_erase.mpr ⟨child_not_root T _ he,mem_univ _⟩
  · exact fun _ he _ hf => child_distinct T he hf
  · intro v hv
    obtain ⟨u,hu,_⟩ := (tree_parent T v).mp (mem_erase.mp hv).1
    exact ⟨(u,v),hu,rfl⟩
  · intros; simp [maskedEntry]

lemma empty_average (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (v : V) (g : S → ℝ) :
    stateAverage P T M ∅ (fun η => g (η v)) = ∑ h, P.pi h * g h := by
  let f := fun (i : V) (h : S) => P.pi h * if i = v then g h else 1
  have h1 (η : V → S) : stateMass P T M ∅ η * g (η v) = ∏ i, f i (η i) := by
    rw [empty_mass]
    unfold f
    rw [prod_mul_distrib,prod_ite_eq']
    simp
  have h2 (i : V) : (∑ h, f i h) = if i = v then (∑ h, P.pi h * g h) else 1 := by
    by_cases h : i = v
    · simp [f,h]
    · simp [f,h,P.total]
  unfold stateAverage
  simp_rw [h1]
  rw [← Fintype.prod_sum f]
  simp_rw [h2]
  simp

lemma prune_kernel (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (v : V) (g : S → ℝ) (s : Finset (V × V)) (hs : s ⊆ T.arcs) :
    ∃ t : Finset (V × V), t ⊆ s ∧ (∀ e ∈ s, nodeDepth T e.2 ≤ nodeDepth T v → e ∈ t) ∧
      (∀ e ∈ t, nodeDepth T e.2 ≤ nodeDepth T v) ∧
      stateAverage P T M s (fun η => g (η v)) =
        stateAverage P T M t (fun η => g (η v)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ e ∈ s, nodeDepth T e.2 ≤ nodeDepth T v
    · exact ⟨s,Subset.rfl,fun _ he _ => he,h,rfl⟩
    push Not at h
    obtain ⟨f,hf,hv⟩ := h
    obtain ⟨e,he,hmax⟩ := exists_max_image s (fun e => nodeDepth T e.2) ⟨f,hf⟩
    have he' : nodeDepth T v < nodeDepth T e.2 := hv.trans_le (hmax f hf)
    have last (b) (hb : b ∈ s) : b.1 ≠ e.2 := by
      intro hb'
      have ht := depth_step T b (hs hb)
      rw [hb'] at ht
      have h1 : nodeDepth T b.2 ≤ nodeDepth T e.2 := hmax b hb
      omega
    obtain ⟨t,ht,hkeep,hsmall,eq⟩ := ih _ (erase_ssubset he) ((erase_subset _ _).trans hs)
    refine ⟨t,ht.trans (erase_subset _ _),fun b hb hd => hkeep b
      (mem_erase.mpr ⟨?_,hb⟩) hd,hsmall,?_⟩
    · intro hbe
      subst b; omega
    · have hne : v ≠ e.2 := fun h => he'.ne (congrArg _ h)
      rw [eliminate_last P T M s e he (hs he) last]
      simp only [Function.update_of_ne hne,← sum_mul,hM e (hs he),one_mul]
      exact eq

lemma root_kernel (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1) (g : S → ℝ)
    (s : Finset (V × V)) (hs : s ⊆ T.arcs) :
    stateAverage P T M s (fun η => g (η T.root)) = ∑ h, P.pi h * g h := by
  obtain ⟨t,ht,_,hsmall,eq⟩ := prune_kernel P T M hM T.root g s hs
  have he : t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have h := hsmall e he
    rw [depth_step T _ (hs (ht he))] at h
    simp [nodeDepth,rootWalk_nil] at h
  rw [eq,he,empty_average]

lemma vertex_kernel (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (hs : ∀ e ∈ T.arcs, ∀ h, (∑ g, P.pi g * M e g h) = P.pi h)
    (v : V) (g : S → ℝ) (s : Finset (V × V)) (ha : s ⊆ T.arcs)
    (hh : ∀ e ∈ T.arcs, nodeDepth T e.2 ≤ nodeDepth T v → e ∈ s) :
    stateAverage P T M s (fun η => g (η v)) = ∑ h, P.pi h * g h := by
  induction v using tree_induction T generalizing s g with
  | root => exact root_kernel P T M hM g s ha
  | step u v huv ih =>
    obtain ⟨t,ht,hkeep,hsmall,eq⟩ := prune_kernel P T M hM v g s ha
    have he : (u,v) ∈ t := hkeep (u,v) (hh _ huv le_rfl) le_rfl
    have last (b) (hb : b ∈ t) : b.1 ≠ v := by
      intro h
      have hd := depth_step T b (ha (ht hb))
      rw [h] at hd
      have hsmall' := hsmall b hb
      omega
    rw [eq,eliminate_last P T M t _ he huv last]
    simp only [Function.update_self]
    have hcap : ∀ e ∈ T.arcs, nodeDepth T e.2 ≤ nodeDepth T u → e ∈ t.erase (u,v) := by
      intro e he' hd
      have hdv : nodeDepth T v = nodeDepth T u + 1 := depth_step T _ huv
      have hl : nodeDepth T e.2 ≤ nodeDepth T v := by omega
      refine mem_erase.mpr ⟨?_,hkeep e (hh e he' hl) hl⟩
      intro h
      subst e
      exact (Nat.not_succ_le_self _) (hdv ▸ hd)
    rw [ih (fun p => ∑ h, M (u,v) p h * g h) _ ((erase_subset _ _).trans (ht.trans ha)) hcap]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hs _ huv]

end RareLandscapeProof
