module
public import StarRefinement.Cuts
@[expose] public noncomputable section
namespace StarRefinement

structure RowCuts (α : Type*) where
  parts : List (List α × PairCol α)
  tail : List α

def pushRow (x : α) (S : RowCuts α) : RowCuts α := match S.parts with
  | [] => ⟨[],x::S.tail⟩
  | (B,a)::rest => ⟨(x::B,a)::rest,S.tail⟩

def readPair : List (PairCol α) → RowCuts α
  | [] => ⟨[],[]⟩
  | q::P =>
    if q.1.isSome then ⟨([],q)::(readPair P).parts,(readPair P).tail⟩
    else match q.2 with
      | none => readPair P
      | some x => pushRow x (readPair P)

def coordinateCuts (c i : Fin k) (S : Cuts (Col α k)) : RowCuts α :=
  ⟨S.parts.map (fun p => (word p.1 i,(p.2 c,p.2 i))),word S.tail i⟩

def rowAssemble (S : RowCuts α) : List (PairCol α) :=
  S.parts.flatMap (fun p => p.1.map (fun x => (none,some x))++[p.2])++
    S.tail.map (fun x => (none,some x))

theorem read_projection (A : Aln α k) (c i : Fin k) :
    readPair (proj A c i) = coordinateCuts c i (splitBy (fun q => (q c).isSome) A) := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    cases hc : q c <;> cases hi : q i <;>
      rcases hs : splitBy (fun q => (q c).isSome) A with ⟨parts,tail⟩ <;>
      cases parts <;>
      simp_all [proj,readPair,coordinateCuts,splitBy,pushRow,word]

theorem readPair_gap (w : List α) : readPair (w.map (fun x => (none,some x))) = ⟨[],w⟩ := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [readPair,ih,pushRow]

theorem readPair_block_anchor (w : List α) (q : PairCol α) (P : List (PairCol α)) (live : q.1.isSome) :
    readPair (w.map (fun x => (none,some x))++q::P) = ⟨(w,q)::(readPair P).parts,(readPair P).tail⟩ := by
  induction w with
  | nil => simp [readPair,live]
  | cons x w ih => simp [readPair,ih,pushRow]

theorem readPair_rowAssemble (S : RowCuts α) (live : ∀ p ∈ S.parts, p.2.1.isSome) :
    readPair (rowAssemble S) = S := by
  rcases S with ⟨parts,tail⟩
  induction parts with
  | nil => exact readPair_gap tail
  | cons p parts ih =>
    have head := live p (by simp)
    have rest := ih (fun p hp => live p (by simp [hp]))
    simp only [rowAssemble,List.flatMap_cons,List.append_assoc,List.singleton_append]
    change readPair (p.1.map (fun x => (none,some x))++p.2::rowAssemble ⟨parts,tail⟩) = _
    rw [readPair_block_anchor _ _ _ head,rest]

theorem read_prescribed (T : Profile α k p) (i : Fin k) :
    readPair (prescribed T i) =
      ⟨(List.finRange p).map (fun j => (T.slots j.castSucc i,(T.anchors j T.center,T.anchors j i))),
        T.slots (Fin.last p) i⟩ := by
  let S : RowCuts α :=
    ⟨(List.finRange p).map (fun j => (T.slots j.castSucc i,(T.anchors j T.center,T.anchors j i))),
        T.slots (Fin.last p) i⟩
  have live : ∀ s ∈ S.parts, s.2.1.isSome := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact T.anchors_live j
  have eq : rowAssemble S = prescribed T i := by
    simp [rowAssemble,S,prescribed,interleave,List.flatMap_map]
  rw [← eq]
  exact readPair_rowAssemble S live

theorem rowAssemble_readPair (P : List (PairCol α)) (legal : ∀ q ∈ P, q.1.isSome || q.2.isSome) :
    rowAssemble (readPair P) = P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have hq := legal q (by simp)
    have tail := ih (fun q hq => legal q (by simp [hq]))
    rcases hs : readPair P with ⟨parts,ending⟩
    cases h1 : q.1 <;> cases h2 : q.2 <;> cases parts <;>
      simp_all [readPair,pushRow,rowAssemble]
    all_goals exact Prod.ext h1.symm h2.symm

theorem proj_isLegal (A : Aln α k) (c i : Fin k) : ∀ q ∈ proj A c i, q.1.isSome || q.2.isSome := by
  intro q hq
  exact (List.mem_filter.mp hq).2

theorem projection_read_injective (P Q : List (PairCol α))
    (hp : ∀ q ∈ P, q.1.isSome || q.2.isSome) (hq : ∀ q ∈ Q, q.1.isSome || q.2.isSome)
    (eq : readPair P = readPair Q) : P = Q := by
  rw [← rowAssemble_readPair P hp,← rowAssemble_readPair Q hq,eq]

end StarRefinement
