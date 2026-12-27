module

public import ReflectiveLevel.HardDefs

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}
variable {z w : Zone V} {i j k' : Fin (n+1)} {l h : Fin n} {m y : Mob V D}

lemma anchor_equal : anchor d z i = anchor d w j ↔ z = w ∧ i = j := by
  cases z <;> cases w <;> simp [anchor, Prod.ext_iff,and_assoc]

lemma anchor_same (ne : i ≠ j) (diff : z ≠ w) :
    skeleton U n (anchor d z i) (anchor d z j) (anchor d w k') := by
  classical
  cases z with
  | none =>
    cases w with
    | none => contradiction
    | some v => simp [skeleton,split,anchor,product,DistinctTriple,ne]
  | some u =>
    cases w with
    | none => simp [skeleton,split,anchor,product,DistinctTriple,ne]
    | some v =>
      by_cases a : u.1 = v.1
      · have b : u.2 ≠ v.2 := fun e => diff (congrArg some (Prod.ext a e))
        simp [skeleton,split,anchor,product,DistinctTriple,ne,a,b]
      simp [skeleton,split,anchor,product,DistinctTriple,ne,a]

lemma anchor_order (p : h < l) :
    skeleton U n (anchor d z l.castSucc) (port d n z) (anchor d z h.castSucc) := by
  have r : l.castSucc ≠ Fin.last n := Fin.castSucc_lt_last l |>.ne
  have t : Fin.last n ≠ h.castSucc := (Fin.castSucc_lt_last h).ne'
  have u : l.castSucc ≠ h.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr p).ne'
  cases z <;> simp [skeleton,split,anchor,port,product,DistinctTriple,comb,
    r,t,u,p,Fin.castSucc_lt_last]

lemma anchor_two (u v : Copy V) (diff : u ≠ v) :
    skeleton U n (anchor d (some u) i) (anchor d (some v) j) (port d n none) := by
  have q : ¬ (u.1 = v.1 ∧ u.2 = v.2) := fun e => diff (Prod.ext e.1 e.2)
  simp [skeleton,split,anchor,port,product,DistinctTriple]
  exact fun a b _ => q ⟨a,b⟩

lemma signal (ok : allowed G m z) (low : h < l) :
    Input G d U n (inl (z,l)) (inr m) (inl (z,h)) := by
  classical
  let σ := fun y => if y = m then z else none
  have valid y : allowed G y (σ y) := by
    by_cases o : y = m
    · subst y;simpa [σ] using ok
    simp [σ,o,allowed]
  refine ⟨by simp [DistinctTriple,low.ne'],.inr ⟨σ,valid,?_⟩⟩
  simpa only [project,fixed,σ,ite_true] using (anchor_order (U:=U) (d:=d) (z:=z) low)

lemma exit (ne : h ≠ l) (m : Mob V D) :
    Input G d U n (inl (z,h)) (inl (z,l)) (inr m) := by
  refine ⟨by simp [DistinctTriple,ne],.inr ?_⟩
  cases z with
  | none =>
    exact ⟨fun a => some (site G a false),fun a => .inr ⟨false,rfl⟩,
      anchor_same (z:=none) (w:=some (site G m false)) (Fin.castSucc_injective _ |>.ne ne) (by simp)⟩
  | some v =>
    exact ⟨fun _ => none,fun _ => .inl rfl,
      anchor_same (z:=some v) (w:=none) (Fin.castSucc_injective _ |>.ne ne) (by simp)⟩

lemma divide (ne : h ≠ l) (diff : z ≠ w) (a : Fin n) :
    Input G d U n (inl (z,h)) (inl (z,l)) (inl (w,a)) :=
  ⟨by simp [DistinctTriple,diff,ne],.inr ⟨fun _ => none,fun _ => .inl rfl,
    anchor_same (Fin.castSucc_injective _ |>.ne ne) diff⟩⟩

lemma summon (ok : allowed G m z) (diff : z ≠ w) :
    Input G d U n (inr m) (inl (z,h)) (inl (w,l)) := by
  classical
  let σ := fun y => if y = m then z else none
  have valid y : allowed G y (σ y) := by
    by_cases o : y = m
    · subst y;simpa [σ] using ok
    simp [σ,o,allowed]
  refine ⟨by simp [DistinctTriple,diff],.inr ⟨σ,valid,?_⟩⟩
  simp only [project,σ,ite_true,fixed,port]
  exact anchor_same (Fin.castSucc_lt_last h).ne' diff

lemma zero_side {u v : Copy V} (diff : u ≠ v) :
    Input G d U n (inl (some u,h)) (inl (some v,l)) (inr m) :=
  ⟨by simp [DistinctTriple,diff],.inr ⟨fun _ => none,fun _ => .inl rfl,anchor_two _ _ diff⟩⟩

lemma occupant (G : D → Bool → V) (z : Zone V) (d : V) : ∃ m, allowed G m z := by
  cases z with
  | none => exact ⟨inl (false,0,d),.inl rfl⟩
  | some v => exact ⟨inl v,.inr ⟨false,rfl⟩⟩

lemma mobility (wf : WellFormed (Input G d U n)) (a b : Fixed V n) (ne : a ≠ b) :
    ∃ m, Input G d U n (inr m) (inl a) (inl b) ∨ Input G d U n (inr m) (inl b) (inl a) := by
  obtain ⟨v,i⟩ := a
  obtain ⟨w,j⟩ := b
  obtain ⟨x,p⟩ := occupant G v d
  refine ⟨x,?_⟩
  by_cases eq : v = w
  · subst w
    rcases lt_or_gt_of_ne (show i ≠ j from fun t => ne (t ▸ rfl)) with l|l
    · exact .inr ((wf.1 _ _ _).mp (signal p l))
    exact .inl ((wf.1 _ _ _).mp (signal p l))
  exact .inl (summon p eq)

lemma alt (d : V) (m : Mob V D) : ∃ y, m ≠ y := by
  by_cases e : m = inl (false,0,d)
  · exact ⟨inl (true,0,d),by simp [e]⟩
  exact ⟨_,e⟩

lemma trivial_input [Fintype V] [Fintype D] (wf : WellFormed (Input G d U n)) :
    SNTrivial (Input G d U n) := by
  classical
  intro A sn
  by_cases small : A.card ≤ 1
  · exact .inl small
  right
  have take {i j l} (a : i ∈ A) (b : l ∈ A) (t : Input G d U n i j l) : j ∈ A :=
    by_contra fun no => (sn _ _ _ a b no).1 t
  have finish (x y : Mob V D) (ne : x ≠ y) (sx : inr x ∈ A) (sy : inr y ∈ A) :
      A.card = Fintype.card (Label V D n) := by
    suffices A = univ by rw [this,card_univ]
    apply eq_univ_of_forall
    intro z
    by_cases q : z = inr x
    · exact q.symm ▸ sx
    by_cases r : z = inr y
    · exact r.symm ▸ sy
    exact take sx sy ⟨⟨Ne.symm q,fun eq => ne (Sum.inr.inj eq),r⟩,
      .inl (by cases z <;> simp [crowded])⟩
  have both (x : Mob V D) (a : Fixed V n) (sx : inr x ∈ A) (ta : inl a ∈ A) :
      A.card = Fintype.card (Label V D n) := by
    obtain ⟨y,ne⟩ := alt d x
    exact finish _ _ ne sx (take sx ta ⟨by simp [DistinctTriple,ne],.inl trivial⟩)
  obtain ⟨i,a,j,b,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
  rcases i with x|x <;> rcases j with y|y
  · obtain ⟨m,h⟩ := mobility wf x y (fun e => ne (congrArg inl e))
    rcases h with t|t
    · exact both _ _ (take a b ((wf.1 _ _ _).mp t)) a
    exact both _ _ (take b a ((wf.1 _ _ _).mp t)) b
  · exact both _ _ b a
  · exact both _ _ a b
  exact finish _ _ (fun e => ne (congrArg inr e)) a b

end ReflectiveLevel.Hard
