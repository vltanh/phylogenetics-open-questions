module
public import OrdinaryBounds
public import Sampling
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction.Spine
open LeafGrowth UniversalHeight

theorem wt_formula (w:List Bool) : wt w=w.length+w.count true := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp [wt,cost,ih] <;> omega

private theorem check_nil (w:List Bool) : accept [] w=true := by cases w <;> rfl
private theorem ones (k:ℕ) (w:List Bool) :
    accept (List.replicate k false) w=decide (k≤w.length) := by
  induction w generalizing k with
  | nil=>cases k <;> rfl
  | cons h w ih=>cases k with
    | zero=>exact check_nil _
    | succ k=>simp [List.replicate_succ,accept,fits,ih]

private theorem twos (k:ℕ) (w:List Bool) :
    accept (List.replicate k true) w=decide (k≤w.count true) := by
  induction w generalizing k with
  | nil=>cases k <;> rfl
  | cons h w ih=>cases k with
    | zero=>exact check_nil _
    | succ k=>cases h with
      | false=>change accept (List.replicate (k+1) true) w=_
               simpa [List.count_cons] using ih (k+1)
      | true=>change accept (List.replicate k true) w=_
              simpa [List.count_cons] using ih k

private theorem skip_ones (a w p:List Bool) :
    accept (List.replicate a.length false++p) (a++w)=accept p w := by
  induction a with
  | nil=>rfl
  | cons h a ih=>simpa [List.replicate_succ,accept,fits] using ih

private theorem fits_length (v w:List Bool) (h:accept v w=true) : v.length≤w.length := by
  induction w generalizing v with
  | nil=>cases v <;> simp_all [accept]
  | cons a w ih=>cases v with
    | nil=>simp
    | cons p v=>
      rw [accept] at h
      split at h
      · simpa using ih _ h
      · have:=ih _ h;simp only [List.length_cons] at *;omega

private theorem reserve (a b:List Bool) (k:ℕ) :
    accept (List.replicate k true++List.replicate b.length false) (a++b)=decide (k≤a.count true) := by
  induction a generalizing k with
  | nil=>cases k with
    | zero=>simp [ones]
    | succ k=>
      apply Bool.eq_false_iff.mpr
      intro e
      have len:=fits_length _ _ e
      simp only [List.length_append,List.length_replicate,List.nil_append] at len;omega
  | cons h a ih=>cases k with
    | zero=>simp [ones];omega
    | succ k=>cases h with
      | false=>change accept (List.replicate (k+1) true++List.replicate b.length false) (a++b)=_
               simpa [List.count_cons] using ih (k+1)
      | true=>change accept (List.replicate k true++List.replicate b.length false) (a++b)=_
              simpa [List.count_cons] using ih k

private theorem mismatch {u v:List Bool} (same:u.length=v.length) (ne:u≠v) :
    ∃ l a b, (u=l++true::a ∧ v=l++false::b) ∨ (v=l++true::a ∧ u=l++false::b) := by
  induction u generalizing v with
  | nil=>have : v=[]:=List.length_eq_zero_iff.mp same.symm;exact (ne this.symm).elim
  | cons x u ih=>cases v with
    | nil=>simp at same
    | cons y v=>
      simp only [List.length_cons,Nat.succ.injEq] at same
      by_cases eq:x=y
      · subst y
        obtain ⟨l,a,b,h⟩:=ih same (fun e=>ne (congrArg (List.cons x) e))
        exact ⟨x::l,a,b,by simpa using h⟩
      · cases x <;> cases y <;> simp_all
        · exact ⟨[],v,u,Or.inr ⟨rfl,rfl⟩⟩
        · exact ⟨[],u,v,Or.inl ⟨rfl,rfl⟩⟩

def Sep (u v:List Bool) (W:ℕ) := ∃p, wt p≤(2*W)/3+1 ∧ accept p u≠accept p v
private theorem Sep.symm {u v W} (s:Sep u v W) : Sep v u W := by
  obtain ⟨p,a,b⟩:=s;exact ⟨p,a,b.symm⟩

private theorem count_false (k:ℕ) : (List.replicate k false).count true=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [List.replicate_succ,ih]

private theorem diff_counts (u v:List Bool) (W:ℕ) (x:wt u=W) (y:wt v=W)
    (less:u.count true<v.count true) : Sep u v W := by
  have a:=wt_formula u;have b:=wt_formula v
  by_cases inexpensive:2*(u.count true+1)≤(2*W)/3+1
  · refine ⟨List.replicate (u.count true+1) true,?_,?_⟩
    · simp [wt_formula];omega
    · simp [twos];omega
  · refine ⟨List.replicate (v.length+1) false,?_,?_⟩
    · simp [wt_formula,count_false];omega
    · simp [ones];omega

private theorem same_counts (l a b:List Bool) (W:ℕ)
    (hu:wt (l++true::a)=W) (hv:wt (l++false::b)=W)
    (cnt:(l++true::a).count true=(l++false::b).count true) :
    Sep (l++true::a) (l++false::b) W := by
  let h:=l.length+1
  let q:=l.count true
  simp [wt_formula] at hu hv cnt
  have len:a.length=b.length:=by omega
  let X:=List.replicate (q+1) true++List.replicate a.length false
  let Y:=List.replicate h false++List.replicate (b.count true) true
  let Z:=List.replicate l.length false++true::List.replicate a.length false
  have dx:accept X (l++true::a)≠accept X (l++false::b):=by
    rw [show l++true::a=(l++[true])++a by simp,show l++false::b=(l++[false])++b by simp]
    dsimp only [X]
    rw [reserve, len, reserve]
    simp [q]
  have dy:accept Y (l++true::a)≠accept Y (l++false::b):=by
    rw [show l++true::a=(l++[true])++a by simp,show l++false::b=(l++[false])++b by simp]
    dsimp only [Y]
    have he (x:Bool):h=(l++[x]).length:=by simp [h]
    rw [he true,skip_ones,←he true,he false,skip_ones,twos,twos]
    simp;omega
  have dz:accept Z (l++true::a)≠accept Z (l++false::b):=by
    dsimp only [Z];rw [skip_ones,skip_ones]
    simp only [accept,fits, Bool.not_true,Bool.false_or,ite_true,Bool.false_eq_true,ite_false,ones,le_refl,decide_true]
    intro e;have le:=fits_length _ _ e.symm; simp only [List.length_cons,List.length_replicate] at le;omega
  have wx:wt X=2*(q+1)+a.length:=by simp [X,wt_formula,count_false];omega
  have wy:wt Y=h+2*b.count true:=by simp [Y,wt_formula,count_false];omega
  have wz:wt Z=h+a.length+1:=by simp [Z,h,wt_formula,count_false];omega
  by_cases small:wt X≤2*W/3+1
  · exact ⟨X,small,dx⟩
  by_cases small':wt Y≤2*W/3+1
  · exact ⟨Y,small',dy⟩
  exact ⟨Z,by dsimp [h,q] at *;omega,dz⟩

theorem separating_word {u v:List Bool} (same:wt u=wt v) (ne:u≠v) : Sep u v (wt u) := by
  rcases lt_trichotomy (u.count true) (v.count true) with diff|eq|diff
  · exact diff_counts _ _ _ rfl same.symm diff
  · have len:u.length=v.length:=by have:=wt_formula u;have:=wt_formula v;omega
    obtain ⟨l,a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=mismatch len ne
    · exact same_counts _ _ _ _ rfl same.symm eq
    · exact (same_counts _ _ _ _ same.symm rfl eq.symm).symm
  · exact (diff_counts _ _ _ same.symm rfl diff).symm

/-- Exact threshold on all leaf/cherry spines with any n≥4, alongside
the matching lower bound on unrestricted reconstruction. -/
theorem upper_spines (n:ℕ) (start:4≤n) : Determines n ((2*n+5)/3) := by
  intro u v su sv same
  by_contra! unequal
  have words:u≠v:=by rintro rfl;exact unequal rfl
  rw [size] at su sv
  obtain ⟨p,small,diff⟩:=separating_word (by omega : wt u=wt v) words
  have d:=set_down (show leaves (tree p)≤(2*n+5)/3 by rw [size];omega)
    (show (2*n+5)/3≤leaves (tree u) by rw [size];omega)
    (show (2*n+5)/3≤leaves (tree v) by rw [size];omega) same (tree p) rfl
  rw [display_iff,display_iff] at d
  exact diff (Bool.eq_iff_iff.mpr d)

end TreeReconstruction.Spine
