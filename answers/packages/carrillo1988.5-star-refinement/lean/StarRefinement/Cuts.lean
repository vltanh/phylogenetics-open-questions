module
public import StarRefinement.LastColumn
@[expose] public noncomputable section
namespace StarRefinement

structure Cuts (β : Type*) where
  parts : List (List β × β)
  tail : List β

def assemble (S : Cuts β) : List β := S.parts.flatMap (fun p => p.1++[p.2])++S.tail

def splitBy (live : β → Bool) : List β → Cuts β
  | [] => ⟨[],[]⟩
  | q::A =>
    let S := splitBy live A
    if live q then ⟨([],q)::S.parts,S.tail⟩
    else match S.parts with
      | [] => ⟨[],q::S.tail⟩
      | (B,a)::rest => ⟨(q::B,a)::rest,S.tail⟩

def cutsProper (live : β → Bool) (S : Cuts β) : Prop :=
  (∀ p ∈ S.parts, (∀ q ∈ p.1, live q = false) ∧ live p.2 = true) ∧
  ∀ q ∈ S.tail, live q = false

theorem assemble_splitBy (live : β → Bool) (A : List β) : assemble (splitBy live A) = A := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    cases hs : splitBy live A with
    | mk parts tail =>
      rw [hs] at ih
      by_cases hq : live q = true
      · simpa [splitBy,hs,hq,assemble] using congrArg (List.cons q) ih
      · have hq : live q = false := by simpa using hq
        cases parts with
        | nil => simpa [splitBy,hs,hq,assemble] using congrArg (List.cons q) ih
        | cons p parts =>
          cases p
          simpa [splitBy,hs,hq,assemble,List.append_assoc] using congrArg (List.cons q) ih

theorem splitBy_proper (live : β → Bool) (A : List β) : cutsProper live (splitBy live A) := by
  induction A with
  | nil => simp [cutsProper,splitBy]
  | cons q A ih =>
    cases hs : splitBy live A with
    | mk parts tail =>
      rw [hs] at ih
      by_cases hq : live q = true
      · simpa [splitBy,hs,hq,cutsProper] using ih
      · have hq : live q = false := by simpa using hq
        cases parts with
        | nil => simpa [splitBy,hs,hq,cutsProper] using ih
        | cons p parts =>
          cases p
          simpa [splitBy,hs,hq,cutsProper] using ih

theorem splitBy_gap (live : β → Bool) (B : List β) (gap : ∀ q ∈ B, live q = false) :
    splitBy live B = ⟨[],B⟩ := by
  induction B with
  | nil => rfl
  | cons q B ih =>
    have hq := gap q (by simp)
    have tail := ih (fun q hq => gap q (by simp [hq]))
    simp [splitBy,hq,tail]

theorem splitBy_block_anchor (live : β → Bool) (B : List β) (a : β) (R : List β)
    (gap : ∀ q ∈ B, live q = false) (anchor : live a = true) :
    splitBy live (B++a::R) = ⟨(B,a)::(splitBy live R).parts,(splitBy live R).tail⟩ := by
  induction B with
  | nil => simp [splitBy,anchor]
  | cons q B ih =>
    have hq := gap q (by simp)
    have tail := ih (fun q hq => gap q (by simp [hq]))
    simp [splitBy,hq,tail]

theorem splitBy_assemble (live : β → Bool) (S : Cuts β) (proper : cutsProper live S) :
    splitBy live (assemble S) = S := by
  rcases S with ⟨parts,tail⟩
  induction parts with
  | nil => exact splitBy_gap live tail proper.2
  | cons p parts ih =>
    have head := proper.1 p (by simp)
    have rest : cutsProper live ⟨parts,tail⟩ :=
      ⟨fun p hp => proper.1 p (by simp [hp]),proper.2⟩
    have next := ih rest
    simp only [assemble,List.flatMap_cons,List.append_assoc,List.singleton_append]
    change splitBy live (p.1++p.2::assemble ⟨parts,tail⟩) = _
    rw [splitBy_block_anchor live p.1 p.2 _ head.1 head.2,next]

theorem split_interleave (T : Profile α k p) (B : Fin (p+1) → Aln α k)
    (gap : ∀ j q, q ∈ B j → q T.center = none) :
    splitBy (fun q => (q T.center).isSome) (interleave B T.anchors) =
      ⟨(List.finRange p).map (fun j => (B j.castSucc,T.anchors j)),B (Fin.last p)⟩ := by
  let S : Cuts (Col α k) := ⟨(List.finRange p).map (fun j => (B j.castSucc,T.anchors j)),B (Fin.last p)⟩
  have proper : cutsProper (fun q => (q T.center).isSome) S := by
    constructor
    · intro s hs
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
      exact ⟨fun q hq => by simp [gap j.castSucc q hq],T.anchors_live j⟩
    · intro q hq
      simp [gap (Fin.last p) q hq]
  have eq : assemble S = interleave B T.anchors := by simp [assemble,S,interleave,List.flatMap_map,Function.comp_def]
  rw [← eq]
  exact splitBy_assemble _ S proper

end StarRefinement
