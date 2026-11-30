module
public import SpineSize
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.BinaryRec

@[expose] public section
namespace UniversalHeight.AllN
open LeafGrowth Finset

def rawCap (i:ℕ):ℕ:=2^(i.factorization 2+1)-1
def cap (n i:ℕ):ℕ:=min (rawCap i) (n-i)

theorem locate (p t:ℕ) (positive:0<t):
    ∃i,p < i ∧ i≤p+t ∧ t≤rawCap i:=by
  let b:=2^t.log2
  have bp:0<b:=Nat.two_pow_pos _
  have small:b≤t:=Nat.log2_self_le positive.ne'
  let i:=b*(p/b+1)
  have congruent:i=b*(p/b)+b:=by dsimp [i];ring
  have split:=Nat.div_add_mod p b
  have rem:=Nat.mod_lt p bp
  have pi:p < i:=by omega
  have dvd:b∣i:=Nat.dvd_mul_right _ _
  have val:t.log2 ≤ i.factorization 2:= (Nat.prime_two.pow_dvd_iff_le_factorization (show i≠0 by omega)).mp dvd
  have high:=Nat.pow_le_pow_right (n:=2) (by decide) (Nat.succ_le_succ val)
  have tBound:=Nat.lt_log2_self (n:=t)
  refine ⟨i,pi,by omega,?_⟩
  unfold rawCap;omega

def host : ℕ→Tree
  | 0=>.leaf
  | n+1=>chain (fun i=>if h:0 < i then host (cap (n+1) i) else .leaf) 0 n
termination_by n=>n
decreasing_by unfold cap;omega

def count (n:ℕ):=leaves (host n)

theorem count_succ (n:ℕ):count (n+1)=1+∑j∈range n,count (cap (n+1) (j+1)):=by
  rw [count,host,chain_size]
  simp [sideSum,count]

theorem count_one:count 1=1:=by rw [count_succ];simp

def tail (n p:ℕ):=chain (fun i=>if 0 < i then host (cap n i) else .leaf) p (n-1-p)

theorem tail_zero (n:ℕ):tail n 0=host n:=by
  cases n with
  | zero=>simp [tail,host,chain]
  | succ n=>simp [tail,host]

theorem tail_next (n p:ℕ) (inside:p+1<n):tail n p=.node (host (cap n (p+1))) (tail n (p+1)):=by
  unfold tail
  conv_lhs=>rw [show n-1-p=(n-1-(p+1))+1 by omega]
  simp only [chain,Nat.zero_lt_succ,ite_true]

private theorem skip (n p k d:ℕ) (inside:p+k<n) (T:Tree)
    (e:Emb T (clip d (tail n (p+k)))):Emb T (clip (d+k) (tail n p)):=by
  induction k generalizing p with
  | zero=>simpa using e
  | succ k ih=>
    have eq:p+(k+1)=(p+1)+k:=by omega
    rw [eq] at e
    have v:=ih (p+1) (by omega) e
    rw [tail_next n p (by omega),show d+(k+1)=(d+k)+1 by omega]
    exact .right v

theorem in_tail (n:ℕ) (T:Tree) (p:ℕ) (fits:p+leaves T≤n):
    Emb T (clip (leaves T-1) (tail n p)):=by
  induction n using Nat.strong_induction_on generalizing T p with
  | h n ih=>
    induction T generalizing p with
    | leaf=>exact .leaf _
    | node l r il ir=>
      simp only [leaves] at fits ⊢
      have join (A B:Tree) (small:leaves A≤leaves B) (fit:p+(leaves A+leaves B)≤n)
          (big:∀p,p+leaves B≤n→Emb B (clip (leaves B-1) (tail n p))):
          Emb (.node A B) (clip (leaves A+leaves B-1) (tail n p)):=by
        have ap:=leaves_pos A;have bp:=leaves_pos B
        obtain ⟨i,ip,itime,large⟩:=locate p (leaves A) ap
        have inside:i<n:=by omega
        have enough:leaves A≤cap n i:=by unfold cap;omega
        have strict:cap n i<n:=by unfold cap;omega
        let d:=leaves A+leaves B-1-(i-p)
        have ea:=ih _ strict A 0 (by simpa using enough)
        rw [tail_zero] at ea
        have eb:=big i (by omega)
        have a':=ea.clip_mono (show leaves A-1≤d by dsimp[d];omega)
        have b':=eb.clip_mono (show leaves B-1≤d by dsimp[d];omega)
        have here:Emb (.node A B) (clip (d+1) (tail n (i-1))):=by
          rw [tail_next n (i-1) (by omega),show i-1+1=i by omega]
          exact .branch a' b'
        have eq:p+(i-1-p)=i-1:=by omega
        have start:=skip n p (i-1-p) (d+1) (by omega) _ (eq ▸ here)
        exact (show d+1+(i-1-p)=leaves A+leaves B-1 by dsimp[d];omega) ▸ start
      rcases le_total (leaves l) (leaves r) with order|order
      · exact join l r order fits ir
      · have result:=(join r l order (by omega) il).swapped
        simpa only [Nat.add_comm (leaves r) (leaves l)] using result

theorem host_height (n:ℕ):height (host n)=n-1:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    have suffix (p k:ℕ) (fit:p+k=n-1):
        height (chain (fun i=>if 0 < i then host (cap n i) else .leaf) p k)=k:=by
      induction k generalizing p with
      | zero=>rfl
      | succ k induction=>
        have inside:p+1<n:=by omega
        have le:cap n (p+1)≤n-(p+1):=min_le_right _ _
        simp only [chain,Nat.zero_lt_succ,ite_true,height];rw [ih _ (by omega),induction (p+1) (by omega)];omega
    rw [←tail_zero n];exact suffix 0 _ (by omega)

theorem clip_eq {T:Tree} {d:ℕ} (enough:height T≤d):clip d T=T:=by
  induction d generalizing T with
  | zero=>cases T with
    | leaf=>rfl
    | node l r=>simp [height] at enough
  | succ d ih=>cases T with
    | leaf=>rfl
    | node l r=>simp only [height] at enough;rw [clip,ih (by omega : height l≤d),ih (by omega : height r≤d)]

theorem host_universal (n:ℕ):Universal n (host n):=by
  intro T sz;have e:=in_tail n T 0 (by omega)
  simpa only [tail_zero,sz,clip_eq (host_height n).le] using e

end UniversalHeight.AllN
