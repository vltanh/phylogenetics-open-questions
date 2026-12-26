module
public import AlignmentScores.Signal
public import AlignmentScores.Triangle

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

section
variable {n : ℕ}

def flat (f : Column n 4) := ∃ x, ∀ i, f i = none ∨ f i = some x

def Neutral (A : List (Column n 4)) (m k : ℕ) :=
  ∃ B, A.Perm (List.replicate m (constCol 2) ++ B) ∧ B.length ≤ k ∧ ∀ f ∈ B, flat f

lemma Neutral.join {A B : List (Column n 4)} {m u k v : ℕ}
    (a : Neutral A m k) (b : Neutral B u v) : Neutral (A ++ B) (m+u) (k+v) := by
  obtain ⟨X,p,px,fx⟩ := a
  obtain ⟨Y,q,py,fy⟩ := b
  refine ⟨X ++ Y,(p.append q).trans ?_,by rw [List.length_append];omega,?_⟩
  · rw [List.replicate_add]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  · intro f h
    exact (List.mem_append.mp h).elim (fx f) (fy f)

abbrev blank (p : Shift n) (m : ℕ) :=
  p.block (d:=p.lag+m) (Nat.le_add_right _ _) (fun _ _ => 2)

lemma blank_original (p : Shift n) (m : ℕ) :
    Neutral (blank p m).original m p.lag := by
  have eq : (blank p m).original = List.replicate (m+p.lag) (constCol 2) := by
    rw [Block.original_list,Nat.add_comm m]
    exact List.ofFn_const (p.lag+m) (constCol 2 : Column n 4)
  rw [eq,List.replicate_add]
  refine ⟨_,List.Perm.refl _,by simp,?_⟩
  intro f h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact ⟨2,fun _ => .inr rfl⟩

lemma blank_output (p : Shift n) (m : ℕ) :
    Neutral (blank p m).output m (p.lag+p.lag) := by
  let c := (blank p m).cell
  have all (w) : flat (c w) := by
    refine ⟨2,fun i => ?_⟩
    cases eq : c w i with
    | none => exact .inl rfl
    | some x =>
      obtain ⟨_,_,rfl⟩ := (Block.cell_some _ _ _ _).mp eq
      exact .inr rfl
  let A := List.ofFn fun i : Fin p.lag => c ((i.castAdd m).castAdd p.lag)
  let B := List.ofFn fun i : Fin p.lag => c (i.natAdd (p.lag+m))
  have mid (j : Fin m) : c ((j.natAdd p.lag).castAdd p.lag) = constCol 2 := by
    funext i
    apply (Shift.entry _ _ _ _ _ _).mpr
    have := p.small i
    exact ⟨⟨p.lag+j.val-p.offset i,by omega⟩,by simp;omega,rfl⟩
  have eq : (blank p m).output = A ++ List.replicate m (constCol 2) ++ B := by
    rw [Block.output_list,List.ofFn_add,List.ofFn_add]
    change A ++ List.ofFn (fun j : Fin m => c ((j.natAdd p.lag).castAdd p.lag)) ++ B = _
    rw [funext mid,List.ofFn_const]
  refine ⟨A ++ B,?_,by simp [A,B],?_⟩
  · rw [eq,List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · intro f h
    rcases List.mem_append.mp h with h|h <;>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h <;> exact all _

def aligned (hn : 4 ≤ n) : Shift n where
  lag := 0
  offset _ := 0
  small _ := le_rfl
  first := ⟨⟨0,by omega⟩,rfl⟩
  last := ⟨⟨0,by omega⟩,rfl⟩

abbrev oneOff (hn : 4 ≤ n) : Shift n where
  lag := 1
  offset i := if i = ⟨0,by omega⟩ then 1 else 0
  small := by intro i; split <;> decide
  first := ⟨⟨1,by omega⟩,by simp⟩
  last := ⟨⟨0,by omega⟩,by simp⟩

abbrev distinct (hn : 4 ≤ n) : Shift n where
  lag := n-1
  offset i := i.val
  small i := by omega
  first := ⟨⟨0,by omega⟩,rfl⟩
  last := ⟨⟨n-1,by omega⟩,rfl⟩

def padding (hn : 4 ≤ n) (u v w : ℕ) :=
  ((blank (aligned hn) u).join (blank (oneOff hn) v)).join (blank (distinct hn) w)

lemma padding_neutral (hn : 4 ≤ n) (u v w : ℕ) :
    Neutral (padding hn u v w).original (u+v+w) n ∧
    Neutral (padding hn u v w).output (u+v+w) (2*n) := by
  simp only [padding,Block.original_join,Block.output_join]
  have a := ((blank_original (aligned hn) u).join (blank_original (oneOff hn) v)).join
    (blank_original (distinct hn) w)
  have b := ((blank_output (aligned hn) u).join (blank_output (oneOff hn) v)).join
    (blank_output (distinct hn) w)
  rw [show (aligned hn).lag + (oneOff hn).lag + (distinct hn).lag = n by
    change 0+1+(n-1) = n; omega] at a
  rw [show (aligned hn).lag + (aligned hn).lag + ((oneOff hn).lag + (oneOff hn).lag) +
    ((distinct hn).lag + (distinct hn).lag) = 2*n by change 0+0+(1+1)+(n-1+(n-1)) = _;omega] at b
  exact ⟨a,b⟩

lemma padding_dims (hn : 4 ≤ n) (u v w : ℕ) :
    (padding hn u v w).size = u+v+w+n ∧ (padding hn u v w).width = u+v+w+2*n := by
  change 0+u+(1+v)+(n-1+w) = _ ∧ 0+u+0+(1+v+1)+(n-1+w+(n-1)) = _
  omega

lemma padding_scores (hn : 4 ≤ n) (u v w : ℕ) :
    (padding hn u v w).full = u ∧
    (padding hn u v w).pairs = (u + (v+1 : ℝ)*(((n:ℝ)-2)/n)) * (PairIndex n).card := by
  have both (p : Shift n) (m) :=
    Shift.block_counts p (d:=p.lag+m) (Nat.le_add_right _ _) (fun _ _ => 2)
  let x : Fin n := ⟨0,by omega⟩
  have one : (PairIndex n).filter (fun q => (oneOff hn).offset q.1 = (oneOff hn).offset q.2) =
      (PairIndex n).filter (fun q => (q.1 = x ↔ q.2 = x)) := by
    ext q
    simp only [mem_filter]
    apply and_congr_right
    intro _
    change ((if q.1 = x then 1 else 0 : ℕ) = (if q.2 = x then 1 else 0)) ↔ _
    by_cases h : q.1 = x <;> by_cases g : q.2 = x <;> simp [h,g]
  have nil : (PairIndex n).filter (fun q => (distinct hn).offset q.1 = (distinct hn).offset q.2) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q h
    obtain ⟨h,eq⟩ := mem_filter.mp h
    exact (mem_filter.mp h).2.ne (Fin.ext eq)
  have al : (PairIndex n).filter (fun q => (aligned hn).offset q.1 = (aligned hn).offset q.2) =
      PairIndex n := filter_true_of_mem (fun _ _ => rfl)
  have ne : n-1 ≠ 0 := by omega
  simp only [padding,Block.full_join,Block.pairs_join,blank,(both _ _).1,(both _ _).2,
    al,one,nil,single_outlier n hn x]
  simp [aligned,ne]
  ring
end

end AlignmentScoresProof
