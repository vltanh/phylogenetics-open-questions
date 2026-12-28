module
public import StackOrientation.Template
@[expose] public noncomputable section
namespace StackOrientation

def feeder : Feed := fun i => ![(3*i+1,false),(3*i+2,false),(3*i+3,true)]

def ringAt (n : ℕ) (bit : Bool) : RingData :=
  if bit then ![(n+1,false),(n+2,true),(n+3,false),(n+4,true)]
  else ![(n+2,true),(n+1,false),(n+4,true),(n+3,false)]

def clauseAt (n : ℕ) (p q : Mark) : ClauseData :=
  if !p.2 then ![(n+4,true),(n+1,false),(n+1,false),(n+3,false),(n+2,true)]
  else if !q.2 then ![(n+1,false),(n+3,true),(n+1,false),(n+3,true),(n+2,false)]
  else ![(n+1,false),(n+1,false),(n+3,true),(n+3,true),(n+2,false)]

theorem feeder_valid (i n : ℕ) (q : Mark) (hq : 3*i+2 < q.1) :
    triangle (previous (0,false) feeder i) (feeder i 0) (feeder i 1) (feeder i 2) q
      (if i+1<n then feeder (i+1) 0 else tip (feeder i 2)) := by
  have e : (previous (0,false) feeder i).1 = 3*i := by
    cases i <;> simp [previous,feeder]
    omega
  split <;> simp +arith [triangle,gate,weight,e,feeder,tip] <;> omega

theorem ring_valid (n : ℕ) (bit pos : Bool) (x p q : Mark)
    (later : n+4 < x.1)
    (compatible : (output (ringAt n bit) pos).2 = true → x.2 = false)
    (hp : p.1 ≤ n) (hq : q.1 ≤ n) (ep : p.2 = false) (eq : q.2 = false) :
    segment (ringAt n bit) (ringAt n bit 3) (ringAt n bit 0) p q x pos := by
  cases bit <;> cases pos <;> simp +arith [ringAt,output,segment,gate,weight,tip,ep,eq] at compatible ⊢ <;>
    (repeat' constructor) <;> first | assumption | omega

theorem clause_valid (n : ℕ) (p q r : Mark) (hp : p.1 ≤ n) (hq : q.1 ≤ n)
    (hr : r.1 ≤ n) (g : p.2 = false ∨ q.2 = false ∨ r.2 = false) :
    connect (clauseAt n p q) p q r := by
  cases a : p.2 <;> cases b : q.2 <;>
    simp +arith [connect,clauseAt,ends,gate,weight,tip,a,b] at g ⊢ <;>
    (repeat' constructor) <;> first | assumption | omega

theorem clause_late (n : ℕ) (p q : Mark) (i : Fin 3) :
    n < (clauseAt n p q i.castSucc.castSucc).1 := by
  fin_cases i <;> cases a : p.2 <;> cases b : q.2 <;> simp [clauseAt,a,b]

theorem clause_receives {v : ClauseData} {p q r : Mark} (h : connect v p q r)
    (i : Fin 3) (t : (![p,q,r] i).2 = true) :
    (v i.castSucc.castSucc).2 = false := by
  have f : ∀ a b c d : Mark, gate a b c d → b.2 = true → a.2 = false := by
    intro a b c d h e
    cases u : a.2
    · rfl
    exact (Bool.false_ne_true ((h.2.2.2.2 u).1.symm.trans e)).elim
  fin_cases i
  · exact f _ _ _ _ h.1 t
  · exact f _ _ _ _ h.2.1 t
  exact f _ _ _ _ h.2.2.1 t
end StackOrientation
