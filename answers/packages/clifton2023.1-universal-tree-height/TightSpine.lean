module
public import DyadicSpine

@[expose] public section
namespace UniversalHeight.Tight
open LeafGrowth

/-- The two target thresholds at each binary scale. -/
def limit (h:ℕ) (full:Bool) := if full then 2^h else 2^h-1

/-- Only a right-truncated slot in a full host needs its endpoint capacity. -/
def slot (h i:ℕ) (full:Bool) : Bool := full && decide (side h i<raw h i)

def host : ℕ→Bool→Tree
  | 0,_=>.leaf
  | h+1,full=>chain (fun i=>host (side (h+1) i) (slot (h+1) i full)) 0 (limit (h+1) full-1)
termination_by h _=>h
decreasing_by have:=side_bound h i;omega

def minus (h:ℕ):=host h false
def plus (h:ℕ):=host h true

theorem side_le_raw (h i:ℕ):side h i≤raw h i:=by
  induction h generalizing i with
  | zero=>rfl
  | succ h ih=>rw [side,raw];split_ifs <;> first | exact ih _ | omega

theorem minus_eq (h:ℕ) : minus (h+1)=chain (fun i=>minus (side (h+1) i)) 0 (2^(h+1)-2):=by
  simp [minus,host,slot,limit,Nat.sub_sub]

theorem plus_eq (h:ℕ) :
    plus (h+1)=chain (fun i=>if side (h+1) i<raw (h+1) i then plus (side (h+1) i) else minus (raw (h+1) i)) 0 (2^(h+1)-1):=by
  rw [plus,host];congr 1
  funext i;by_cases small:side (h+1) i<raw (h+1) i
  · simp [plus,slot,small]
  · have eq:=le_antisymm (side_le_raw (h+1) i) (le_of_not_gt small)
    simp [minus,slot,eq]

theorem limit_bound (h:ℕ) (full:Bool):limit h full≤2^h:=by cases full <;> simp [limit]

/-- A raw slot can be used for all t strictly smaller than its power.
The clipped right boundary realizes the minimum of that capacity and the
remaining number of leaves. -/
theorem slot_capacity (h i:ℕ) (full:Bool) (pos:0 < i) (inside:i<limit h full):
    limit (side h i) (slot h i full)=min (2^(raw h i)-1) (limit h full-i):=by
  have inn:i<2^h:=inside.trans_le (limit_bound h full)
  have cap:=capacity h i pos inn
  have positive:=Nat.two_pow_pos (raw h i)
  cases full with
  | false=>simp only [limit,slot,Bool.false_and,Bool.false_eq_true,ite_false] at *;omega
  | true=>
    simp only [limit,slot,Bool.true_and,decide_eq_true_eq,ite_true] at *
    by_cases trunc:side h i<raw h i
    · have lt:=Nat.pow_lt_pow_right (by decide : 1<2) trunc
      simp [trunc];omega
    · have eq:=le_antisymm (side_le_raw h i) (le_of_not_gt trunc)
      rw [eq] at cap
      simp only [eq,lt_self_iff_false,ite_false];omega

def tail (h p:ℕ) (full:Bool) :=
  chain (fun i=>host (side h i) (slot h i full)) p (limit h full-1-p)

theorem tail_zero (h:ℕ) (full:Bool):tail h 0 full=host h full:=by
  cases h with
  | zero=>cases full <;> simp [tail,host,chain,limit]
  | succ h=>simp [tail,host]

theorem tail_next (h p:ℕ) (full:Bool) (inside:p+1<limit h full):
    tail h p full=.node (host (side h (p+1)) (slot h (p+1) full)) (tail h (p+1) full):=by
  unfold tail;conv_lhs=>rw [show limit h full-1-p=(limit h full-1-(p+1))+1 by omega]
  rfl

private theorem skip (h p k d:ℕ) (full:Bool) (inside:p+k<limit h full) (T:Tree)
    (e:Emb T (clip d (tail h (p+k) full))):Emb T (clip (d+k) (tail h p full)):=by
  induction k generalizing p with
  | zero=>simpa using e
  | succ k ih=>
    have eq:p+(k+1)=(p+1)+k:=by omega
    rw [eq] at e
    have v:=ih (p+1) (by omega) e
    rw [tail_next h p full (by omega),show d+(k+1)=(d+k)+1 by omega]
    exact .right v

theorem in_tail (h:ℕ) (T:Tree) (p:ℕ) (full:Bool) (fits:p+leaves T≤limit h full):
    Emb T (clip (leaves T-1) (tail h p full)):=by
  induction h using Nat.strong_induction_on generalizing T p full with
  | h h ih=>
    induction T generalizing p with
    | leaf=>exact .leaf _
    | node l r il ir=>
      simp only [leaves] at fits ⊢
      have join (A B:Tree) (small:leaves A≤leaves B) (fit:p+(leaves A+leaves B)≤limit h full)
          (big:∀p,p+leaves B≤limit h full→Emb B (clip (leaves B-1) (tail h p full))):
          Emb (.node A B) (clip (leaves A+leaves B-1) (tail h p full)):=by
        have ap:=leaves_pos A;have bp:=leaves_pos B
        have bound:=limit_bound h full
        obtain ⟨i,ip,itime,rawLarge⟩:=locate_strict h p (leaves A) ap (by omega)
        have inside:i<limit h full:=by omega
        have enough:leaves A≤limit (side h i) (slot h i full):=by
          rw [slot_capacity h i full (by omega) inside];omega
        have strict:side h i<h:=by
          cases h with
          | zero=>simp at bound;omega
          | succ h=>exact Nat.lt_succ_of_le (side_bound ..)
        let d:=leaves A+leaves B-1-(i-p)
        have ea:=ih _ strict A 0 (slot h i full) (by simpa using enough)
        rw [tail_zero] at ea
        have eb:=big i (by omega)
        have a':=ea.clip_mono (show leaves A-1≤d by dsimp[d];omega)
        have b':=eb.clip_mono (show leaves B-1≤d by dsimp[d];omega)
        have here:Emb (.node A B) (clip (d+1) (tail h (i-1) full)):=by
          rw [tail_next h (i-1) full (by omega),show i-1+1=i by omega]
          exact .branch a' b'
        have eq:p+(i-1-p)=i-1:=by omega
        have start:=skip h p (i-1-p) (d+1) full (by omega) _ (eq ▸ here)
        exact (show d+1+(i-1-p)=leaves A+leaves B-1 by dsimp[d];omega) ▸ start
      rcases le_total (leaves l) (leaves r) with order|order
      · exact join l r order fits ir
      · have result:=(join r l order (by omega) il).swapped
        simpa only [Nat.add_comm (leaves r) (leaves l)] using result

theorem universal (h n:ℕ) (full:Bool) (fits:n≤limit h full):Universal n (clip (n-1) (host h full)):=by
  intro T size;have e:=in_tail h T 0 full (by simpa [size] using fits)
  simpa only [size,tail_zero] using e

theorem exact_height (h n:ℕ) (full:Bool) (fits:n+1≤limit h full):height (clip n (host h full))=n:=
  le_antisymm (clip_height ..) (universal_height (universal h (n+1) full fits))

/-- Exact height holds already for the uncut host. Every side tree has
at most the height remaining after its attachment point. -/
theorem host_height (h:ℕ) (full:Bool):height (host h full)=limit h full-1:=by
  induction h using Nat.strong_induction_on generalizing full with
  | h h ih=>
    have suffix (p k:ℕ) (fit:p+k=limit h full-1):
        height (chain (fun i=>host (side h i) (slot h i full)) p k)=k:=by
      induction k generalizing p with
      | zero=>rfl
      | succ k induction=>
        have inside:p+1<limit h full:=by omega
        have strict:side h (p+1)<h:=by
          cases h with
          | zero=>have:=limit_bound 0 full;simp at this;omega
          | succ h=>exact Nat.lt_succ_of_le (side_bound ..)
        have le:=min_le_right (2^(raw h (p+1))-1) (limit h full-(p+1))
        rw [←slot_capacity h (p+1) full (by omega) inside] at le
        rw [chain,height,ih _ strict _,induction (p+1) (by omega)];omega
    rw [←tail_zero h full];exact suffix 0 _ (by omega)

end UniversalHeight.Tight
