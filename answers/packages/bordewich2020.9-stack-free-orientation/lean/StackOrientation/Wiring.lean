module
public import StackOrientation.Sat
@[expose] public noncomputable section
namespace StackOrientation

variable {C : Type} {N : ℕ}

def tag (F : Feed) (R : Occ C → RingData) (K : C → ClauseData) : Hub C N → Mark
  | .inl (i,k) => F i.val k
  | .inr (.inl (i,k)) => R i k
  | .inr (.inr (j,k)) => K j k

theorem viable (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    ∃ l, degreesOnly (cable σ pos idx) l := by
  let R := fun _ : Occ C => ringAt (3*N) true
  let K := fun _ : C => clauseAt (3*N+4) (0,false) (0,false)
  refine ⟨tag feeder R K,?_⟩
  rintro (⟨i,a⟩|⟨i,a⟩|⟨j,a⟩)
  · have lt := i.isLt
    fin_cases a
    · by_cases e : i.val = 0
      · simp [tag,cable,gate,weight,plug,readSocket,feeder,supply,e]
      simp [tag,cable,gate,weight,plug,readSocket,feeder,supply,e]
      omega
    · cases e : (idx.symm i).2 <;>
        simp +arith [tag,R,cable,gate,weight,plug,readSocket,feeder,supply,loopNode,ringAt,e] <;>
        omega
    by_cases e : i.val+1 < N <;>
      simp +arith [tag,cable,gate,weight,plug,readSocket,feeder,supply,e,tip]
  · have p := (idx (i,false)).isLt
    have q := (idx (i,true)).isLt
    rcases i with ⟨j,k⟩
    fin_cases a
    · simp +arith [tag,R,cable,gate,weight,plug,readSocket,feeder,supply,loopNode,ringAt]
      omega
    · simp +arith [tag,R,cable,gate,weight,plug,readSocket,feeder,supply,loopNode,ringAt]
      omega
    all_goals
      cases e : pos (j,k) <;>
        simp +arith [tag,R,K,cable,gate,weight,plug,readSocket,loopNode,ringAt,terminal,tip,clauseAt,e]
      fin_cases k <;> simp +arith
  fin_cases a <;> simp +arith [tag,R,K,cable,gate,weight,plug,readSocket,loopNode,ringAt,
    terminal,tip,clauseAt]
  all_goals split_ifs <;> simp +arith

end StackOrientation
