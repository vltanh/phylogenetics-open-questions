module

public import AfricanRootBackbones.Depth

@[expose] public section

namespace AfricanRootBackbones

theorem witness_count {α : Type} [DecidableEq α] (A : Finset α) (d : ℕ) :
    (witnessLists d A).card = A.card.descFactorial d := by
  induction d generalizing A with
  | zero => simp [witnessLists]
  | succ d ih =>
    have hd : (↑A : Set α).PairwiseDisjoint
        (fun a => (witnessLists d (A.erase a)).image (List.cons a)) := by
      intro a _ b _ hn
      refine Finset.disjoint_left.mpr ?_
      rintro w ha hb
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
      exact hn (List.cons.inj he).1.symm
    rw [witnessLists, Finset.card_biUnion hd]
    calc
      _ = ∑ a ∈ A, (A.card-1).descFactorial d := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.card_image_of_injective _ List.cons_injective, ih, Finset.card_erase_of_mem ha]
      _ = A.card.descFactorial (d+1) := by
        rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        cases he : A.card with
        | zero => simp
        | succ k => simpa only [Nat.add_sub_cancel] using (Nat.succ_descFactorial_succ k d).symm

private def cladeBool {α : Type} [DecidableEq α] (C : Finset α) : Tree α → Bool
  | .leaf a => decide (C = {a})
  | .fork l r => decide (C = (l.leaves ++ r.leaves).toFinset) || cladeBool C l || cladeBool C r

private theorem cladeBool_spec {α : Type} [DecidableEq α] (C : Finset α) (t : Tree α) :
    cladeBool C t = true ↔ hasClade C t := by
  induction t with
  | leaf a => simp [cladeBool,hasClade]
  | fork l r ihl ihr => simp only [cladeBool,hasClade,Bool.or_eq_true,decide_eq_true_eq,ihl,ihr,or_assoc]

private def quartetCases : List (Tree FourTip) :=
  [.fork (.leaf .a) (.fork (.leaf .b) (.fork (.leaf .x) (.leaf .y))),
   .fork (.leaf .b) (.fork (.leaf .a) (.fork (.leaf .x) (.leaf .y))),
   .fork (.fork (.leaf .a) (.leaf .b)) (.fork (.leaf .x) (.leaf .y)),
   .fork (.fork (.leaf .a) (.leaf .x)) (.fork (.leaf .b) (.leaf .y))]

private theorem quartet_valid (t : Tree FourTip) (ht : t ∈ quartetCases) : t.validOn Finset.univ := by
  simp only [quartetCases,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> unfold Tree.validOn <;> decide +kernel

private theorem distinguishing_quartet (p : Bool) (C : Finset FourTip) :
    (quartetCases.any (fun t =>
      decide (2 ≤ targetDepth fourTarget t) !=
        (if p then cladeBool C t else !cladeBool C t))) = true := by
  have h : ∀ (p : Bool) (C : Finset FourTip),
    (quartetCases.any (fun t => decide (2 ≤ targetDepth fourTarget t) !=
      (if p then cladeBool C t else !cladeBool C t))) = true := by decide +kernel
  exact h p C

theorem no_single_clade (positive : Bool) (cluster : Finset FourTip) :
    ¬ ∀ t : Tree FourTip, t.validOn Finset.univ →
      (2 ≤ targetDepth fourTarget t ↔ cladeConstraint positive cluster t) := by
  intro h
  obtain ⟨t,ht,hne⟩ := List.any_eq_true.mp (distinguishing_quartet positive cluster)
  have he := h t (quartet_valid t ht)
  have heq : decide (2 ≤ targetDepth fourTarget t) =
      (if positive then cladeBool cluster t else !cladeBool cluster t) := by
    apply Bool.eq_iff_iff.mpr
    have hfalse : cladeBool cluster t = false ↔ ¬ hasClade cluster t := by
      rw [← Bool.not_eq_true,cladeBool_spec]
    cases positive <;> simp [cladeConstraint,cladeBool_spec,hfalse,he]
  rw [heq] at hne
  simp at hne

theorem constrained_profile {α : Type} [DecidableEq α]
    (X B : Finset α) (space : Finset (Tree α)) (d : ℕ) (score : Tree α → ℝ)
    (hValid : ∀ t ∈ space, t.validOn X) (hSize : 2 ≤ X.card)
    (hTarget : B.Nonempty) (hSubset : B ⊆ X)
    (hFeasible : ∃ t ∈ space, d ≤ targetDepth B t) :
    sSup {r : ℝ | ∃ t ∈ space, d ≤ targetDepth B t ∧ score t = r} =
      sSup {m : ℝ | ∃ witnesses ∈ witnessLists d (X \ B),
        (∃ t ∈ space, displaysBackbone B witnesses t) ∧
        m = sSup {r : ℝ | ∃ t ∈ space, displaysBackbone B witnesses t ∧ score t = r}} := by
  let region := witnessLists d (X \ B)
  let all := {r : ℝ | ∃ t ∈ space, d ≤ targetDepth B t ∧ score t = r}
  let cell (w : List α) := {r : ℝ | ∃ t ∈ space, displaysBackbone B w t ∧ score t = r}
  let outer := {r : ℝ | ∃ w ∈ region, (cell w).Nonempty ∧ r = sSup (cell w)}
  have he : all.Nonempty := by
    obtain ⟨t,ht,hd⟩ := hFeasible
    exact ⟨score t,t,ht,hd,rfl⟩
  have hf : BddAbove all := ((space.finite_toSet.image score).subset
    (fun _ ⟨t,ht,_,hs⟩ => ⟨t,ht,hs⟩ : all ⊆ score '' ↑space)).bddAbove
  have hcell (ws : List α) (hws : ws ∈ region) : cell ws ⊆ all := by
    rintro _ ⟨t,ht,hw,hr⟩
    exact ⟨t,ht,(depth_iff_backbone X B t d (hValid t ht) hSize hTarget hSubset).mpr ⟨ws,hws,hw⟩,hr⟩
  have hcover : ∀ r ∈ all, ∃ w ∈ region, r ∈ cell w := by
    rintro r ⟨t,ht,hd,hr⟩
    obtain ⟨w,hw,hb⟩ := (depth_iff_backbone X B t d (hValid t ht) hSize hTarget hSubset).mp hd
    exact ⟨w,hw,t,ht,hb,hr⟩
  have hu : ∀ x ∈ outer, x ≤ sSup all := by
    rintro x ⟨w,hw,hne,rfl⟩
    exact csSup_le hne (fun r hr => le_csSup hf (hcell w hw hr))
  have houter : BddAbove outer := ⟨_,hu⟩
  have hou : outer.Nonempty := by
    obtain ⟨x,hx⟩ := he
    obtain ⟨w,hw,hxw⟩ := hcover x hx
    exact ⟨sSup (cell w),w,hw,⟨x,hxw⟩,rfl⟩
  have hsup : sSup all = sSup outer := by
    apply le_antisymm
    · apply csSup_le he
      intro x hx
      obtain ⟨w,hw,hxw⟩ := hcover x hx
      exact (le_csSup (hf.mono (hcell w hw)) hxw).trans
        (le_csSup houter ⟨w,hw,⟨x,hxw⟩,rfl⟩)
    · exact csSup_le hou hu
  rw [hsup]
  congr 1
  ext y
  constructor
  · rintro ⟨w,hw,⟨r,t,ht,hb,_⟩,hr⟩
    exact ⟨w,hw,⟨t,ht,hb⟩,hr⟩
  · rintro ⟨w,hw,⟨t,ht,hb⟩,hr⟩
    exact ⟨w,hw,⟨score t,t,ht,hb,rfl⟩,hr⟩

private theorem leafPath_unique {α : Type} (t : Tree α) (a b : α) (path : List Bool)
    (ha : isLeafPath t a path) (hb : isLeafPath t b path) : a = b := by
  induction t generalizing path with
  | leaf x =>
    cases path with
    | nil => exact (show x = a from ha).symm.trans hb
    | cons k path => exact False.elim ha
  | fork l r ihl ihr =>
    cases path with
    | nil => exact False.elim ha
    | cons k path =>
      cases k
      · exact ihl path ha hb
      · exact ihr path ha hb

theorem unconstrained_geography {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X) (hSize : 2 ≤ X.card) :
    ∃ state : List Bool → Bool,
      state [] = false ∧
      ∀ a path, isLeafPath t a path → state path = decide (a ∈ B) := by
  classical
  refine ⟨fun path => decide (∃ a ∈ B, isLeafPath t a path),?_,?_⟩
  · cases t with
    | leaf a =>
      have he : X = {a} := by simpa using hValid.2.symm
      simp [he] at hSize
    | fork l r => simp [isLeafPath]
  · intro a path ha
    have he : (∃ b ∈ B, isLeafPath t b path) ↔ a ∈ B := by
      constructor
      · rintro ⟨b,hb,hp⟩
        exact (leafPath_unique t b a path hp ha) ▸ hb
      · intro h
        exact ⟨a,h,ha⟩
    simp only [he]

end AfricanRootBackbones
