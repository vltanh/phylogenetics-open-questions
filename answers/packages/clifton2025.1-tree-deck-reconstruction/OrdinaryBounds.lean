module
public import Ordinary
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction.Spine
open LeafGrowth UniversalHeight

def Agree (k:ℕ) (u v:List Bool) := ∀p,wt p<k → accept p u=accept p v

theorem length_cost (p:List Bool) : p.length≤wt p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp only [List.length_cons,wt];cases a <;> simp only [cost] <;> omega

theorem extend_agree {k u v} (h:Agree k u v) : Agree (k+2) (false::true::u) (false::true::v) := by
  intro p small
  cases p with
  | nil=>rfl
  | cons a p=>cases a with
    | true=>simp only [accept,fits,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,ite_true]
            exact h p (by simp [wt,cost] at small;omega)
    | false=>cases p with
      | nil=>rfl
      | cons b p=>cases b <;> simp only [accept,fits,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,ite_true]
                  all_goals exact h p (by simp [wt,cost] at small;omega)

private theorem same_card {s t H:Tree} (eq:code s=code t) : Emb s H↔Emb t H := by rw [emb_iff,emb_iff,eq]

theorem deck_agree {d u v} (agree:Agree d u v) {k:ℕ} (small:k<d+2) : SameSet k (tree u) (tree v) := by
  intro t ht
  have transfer (a b:List Bool) (h:Agree d a b) (e:Emb t (tree a)) : Emb t (tree b) := by
    rcases represented a t e with tip|⟨x,eq⟩
    · exact (same_card tip).mpr (.leaf _)
    · have len:=code_size eq;rw [size,ht] at len
      have test:= (display_iff x a).mp ((same_card eq).mp e)
      rw [h x (by omega)] at test
      exact (same_card eq).mpr ((display_iff x b).mpr test)
  exact ⟨transfer u v agree,transfer v u (fun p h=>(agree p h).symm)⟩

def grow : ℕ→List Bool→List Bool
  | 0,w=>w
  | j+1,w=>false::true::grow j w

def baseLeft : Fin 3→List Bool := ![[false,false],[false,true],[false,true,false]]
def baseRight : Fin 3→List Bool := ![[true],[true,false],[false,false,true]]
def baseTest : Fin 3→List Bool := ![[false,false],[false,true],[true,false]]
def threshold (r:Fin 3) := if r.val=0 then 2 else 3

theorem bases_agree (r:Fin 3) : Agree (threshold r) (baseLeft r) (baseRight r) := by
  intro p small
  have hi:threshold r≤3:=by unfold threshold;split <;> omega
  have len:=length_cost p
  cases p with
  | nil=>fin_cases r <;> rfl
  | cons a p=>cases p with
    | nil=>revert small;fin_cases r <;> cases a <;> decide
    | cons b p=>cases p with
      | nil=>revert small;fin_cases r <;> cases a <;> cases b <;> decide
      | cons c p=>simp only [List.length_cons] at len;omega

theorem weight_grow (j:ℕ) (w:List Bool) : wt (grow j w)=3*j+wt w := by
  induction j with
  | zero=>simp [grow]
  | succ j ih=>simp only [grow,wt,cost,ih];omega

theorem grow_agree (j:ℕ) (r:Fin 3) :
    Agree (2*j+threshold r) (grow j (baseLeft r)) (grow j (baseRight r)) := by
  induction j with
  | zero=>simpa [grow] using bases_agree r
  | succ j ih=>simpa only [grow,show 2*(j+1)+threshold r=2*j+threshold r+2 by omega] using extend_agree ih

def test (j:ℕ) (r:Fin 3) := List.replicate j true ++ baseTest r
theorem distinguishing (j:ℕ) (r:Fin 3) :
    accept (test j r) (grow j (baseLeft r))=true ∧
    accept (test j r) (grow j (baseRight r))=false ∧ wt (test j r)=2*j+threshold r := by
  induction j with
  | zero=>fin_cases r <;> decide
  | succ j ih=>simp only [test,List.replicate_succ,List.cons_append,grow,accept,fits,
                            Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,ite_true,wt,cost]
               change _∧_∧2+wt (test j r)=_
               exact ⟨ih.1,ih.2.1,by rw [ih.2.2];omega⟩

theorem grow_size (j:ℕ) (r:Fin 3) :
    leaves (tree (grow j (baseLeft r)))=3*j+4+r.val ∧
    leaves (tree (grow j (baseRight r)))=3*j+4+r.val := by
  simp only [size,weight_grow]
  fin_cases r <;> simp +decide [baseLeft,baseRight,wt,cost] <;> omega

theorem grow_ne (j:ℕ) (r:Fin 3) :
    code (tree (grow j (baseLeft r)))≠code (tree (grow j (baseRight r))) := by
  intro eq
  have hit:Emb (tree (test j r)) (tree (grow j (baseLeft r))):=(display_iff ..).mpr (distinguishing j r).1
  have same:=congrFun (host_invariant eq) (tree (test j r))
  simp only [profile,Int.natCast_inj] at same
  have pos:0<multiplicity (tree (test j r)) (tree (grow j (baseRight r))):=same ▸ (positive_iff ..).mpr hit
  have emp:=(display_iff ..).mp ((positive_iff ..).mp pos)
  rw [(distinguishing j r).2.1] at emp;contradiction

def Determines (n k:ℕ) := ∀u v:List Bool,leaves (tree u)=n → leaves (tree v)=n →
    SameSet k (tree u) (tree v) → code (tree u)=code (tree v)

theorem lower_spines (n k:ℕ) (start:4≤n) (small:k<(2*n+5)/3) : ¬Determines n k := by
  let j:=(n-4)/3
  let r:Fin 3:=⟨(n-4)%3,Nat.mod_lt _ (by decide)⟩
  have dec:n=3*j+4+r.val:=by dsimp [j,r];omega
  have bound:k<2*j+threshold r+2:=by
    have cases':r.val=0 ∨ r.val=1 ∨ r.val=2:=by omega
    unfold threshold;split_ifs <;> omega
  intro reconstruct
  obtain ⟨a,b⟩:=grow_size j r
  exact grow_ne j r (reconstruct _ _ (a.trans dec.symm) (b.trans dec.symm) (deck_agree (grow_agree j r) bound))

theorem set_lower (n k:ℕ) (start:4≤n) (small:k<(2*n+5)/3) : ¬DeterminesSet n k := by
  intro h;exact lower_spines n k start small (fun u v=>h (tree u) (tree v))

end TreeReconstruction.Spine
