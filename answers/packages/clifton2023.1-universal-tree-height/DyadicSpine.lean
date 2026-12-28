module
public import UniversalHeight

@[expose] public section
namespace UniversalHeight
open LeafGrowth

/-- Capacity exponents on the open unit intervals of a recursively bisected line. -/
def raw : ℕ→ℕ→ℕ
  | 0,_=>0
  | h+1,i=>if i < 2^h then raw h i else if i=2^h then h+1 else raw h (i-2^h)
def side : ℕ→ℕ→ℕ
  | 0,_=>0
  | h+1,i=>if i < 2^h then raw h i else if i=2^h then h else side h (i-2^h)

theorem raw_le (h i:ℕ) : raw h i≤h := by
  induction h generalizing i with
  | zero=>rfl
  | succ h ih=>rw [raw];split_ifs <;> first | exact Nat.le_succ_of_le (ih _) | rfl

theorem side_bound (h i:ℕ) : side (h+1) i≤h := by
  induction h generalizing i with
  | zero=>simp [side,raw]
  | succ h ih=>
    rw [side];split_ifs <;> first | exact raw_le .. | rfl | exact Nat.le_succ_of_le (ih _)

theorem capacity (h i:ℕ) (pos:0 < i) (inside:i < 2^h) :
    2^(side h i)=min (2^(raw h i)) (2^h-i) := by
  induction h generalizing i with
  | zero=>simp at inside;omega
  | succ h ih=>
    rw [raw,side]
    rw [show 2^(h+1)=2^h*2 by rw [pow_succ]] at inside ⊢
    by_cases left:i < 2^h
    · simp only [left,ite_true]
      have m:=Nat.pow_le_pow_right (n:=2) (by decide) (raw_le h i)
      omega
    by_cases mid:i=2^h
    · subst i;simp [pow_succ];omega
    · simp only [left,mid,ite_false]
      have r:=ih (i-2^h) (by omega) (by omega)
      rw [r];omega

/-- Every interval of t spine positions contains one of raw capacity ≥t. -/
theorem locate_strict (h p t:ℕ) (pos:0 < t) (inside:p+t < 2^h) :
    ∃ i, p < i ∧ i≤p+t ∧ t < 2^(raw h i) := by
  induction h generalizing p t with
  | zero=>simp at inside;omega
  | succ h ih=>
    rw [pow_succ] at inside
    by_cases left:p+t < 2^h
    · obtain ⟨i,ip,it,b⟩:=ih _ _ pos left
      exact ⟨i,ip,it,by simpa [raw,show i < 2^h by omega] using b⟩
    by_cases right:2^h≤p
    · obtain ⟨i,ip,it,b⟩:=ih (p-2^h) t pos (by omega)
      refine ⟨i+2^h,by omega,by omega,?_⟩
      simpa [raw,show ¬i+2^h < 2^h by omega,show i+2^h≠2^h by omega,show i≠0 by omega] using b
    · exact ⟨2^h,by omega,by omega,by simp [raw,pow_succ];omega⟩

theorem locate (h p t:ℕ) (pos:0 < t) (inside:p+t < 2^h) :
    ∃ i, p < i ∧ i≤p+t ∧ t≤2^(raw h i) := by
  obtain ⟨i,a,b,c⟩:=locate_strict h p t pos inside
  exact ⟨i,a,b,c.le⟩

/-- A right spine with the given sequence of side hosts. -/
def chain (f:ℕ→Tree) (p:ℕ) : ℕ→Tree
  | 0=>.leaf
  | k+1=>.node (f (p+1)) (chain f (p+1) k)

def host : ℕ→Tree
  | 0=>.leaf
  | h+1=>chain (fun i=>host (side (h+1) i)) 0 (2^(h+1)-1)
termination_by h=>h
decreasing_by have:=side_bound h i;omega

def tail (h p:ℕ) := chain (fun i=>host (side h i)) p (2^h-1-p)

theorem tail_zero (h:ℕ) : tail h 0=host h := by cases h <;> simp [tail,host,chain]
theorem tail_next (h p:ℕ) (inside:p+1 < 2^h) :
    tail h p=.node (host (side h (p+1))) (tail h (p+1)) := by
  unfold tail
  conv_lhs=>rw [show 2^h-1-p=(2^h-1-(p+1))+1 by omega]
  rfl

private theorem skip (h p k d:ℕ) (inside:p+k < 2^h) (T:Tree)
    (e:Emb T (clip d (tail h (p+k)))) : Emb T (clip (d+k) (tail h p)) := by
  induction k generalizing p with
  | zero=>simpa using e
  | succ k ih=>
    have eq:p+(k+1)=(p+1)+k:=by omega
    rw [eq] at e
    have v:=ih (p+1) (by omega) e
    rw [tail_next h p (by omega),show d+(k+1)=(d+k)+1 by omega]
    exact .right v

/-- Starting after p spine slots, every t-leaf target fits within t−1 more
levels whenever p+t≤2^h. This explicitly bounds the embedding depth. -/
theorem in_tail (h:ℕ) (T:Tree) (p:ℕ) (fits:p+leaves T≤2^h) :
    Emb T (clip (leaves T-1) (tail h p)) := by
  induction h using Nat.strong_induction_on generalizing T p with
  | h h ih=>
    induction T generalizing p with
    | leaf=>exact .leaf _
    | node l r il ir=>
      simp only [leaves] at fits ⊢
      have join (A B:Tree) (small:leaves A≤leaves B) (fit:p+(leaves A+leaves B)≤2^h)
          (big:∀ p,p+leaves B≤2^h → Emb B (clip (leaves B-1) (tail h p))) :
          Emb (.node A B) (clip (leaves A+leaves B-1) (tail h p)) := by
        have ap:=leaves_pos A;have bp:=leaves_pos B
        obtain ⟨i,ip,ilim,gap⟩:=locate h p (leaves A) ap (by omega)
        have inside:i < 2^h:=by omega
        have cap:leaves A≤2^(side h i):=by rw [capacity _ _ (by omega) inside];omega
        have strict:side h i < h:=by
          cases h with
          | zero=>simp at inside;omega
          | succ h=>exact Nat.lt_succ_of_le (side_bound ..)
        let d:=leaves A+leaves B-1-(i-p)
        have ea:=ih _ strict A 0 (by simpa using cap)
        rw [tail_zero] at ea
        have eb:=big i (by omega)
        have a':=ea.clip_mono (show leaves A-1≤d by dsimp[d];omega)
        have b':=eb.clip_mono (show leaves B-1≤d by dsimp[d];omega)
        have here:Emb (.node A B) (clip (d+1) (tail h (i-1))) := by
          rw [tail_next h (i-1) (by omega),show i-1+1=i by omega]
          exact .branch a' b'
        have eq:p+(i-1-p)=i-1:=by omega
        have start:=skip h p (i-1-p) (d+1) (by omega) _ (eq ▸ here)
        exact (show d+1+(i-1-p)=leaves A+leaves B-1 by dsimp[d];omega) ▸ start
      rcases le_total (leaves l) (leaves r) with ord|ord
      · exact join l r ord fits ir
      · have result:=(join r l ord (by omega) il).swapped
        simpa only [Nat.add_comm (leaves r) (leaves l)] using result

theorem truncated_universal (h n:ℕ) (fits:n≤2^h) :
    Universal n (clip (n-1) (host h)) := by
  intro t sz
  have e:=in_tail h t 0 (by simpa [sz] using fits)
  simpa only [sz,tail_zero] using e

theorem exact_height (h n:ℕ) (fits:n+1≤2^h) : height (clip n (host h))=n :=
  le_antisymm (clip_height ..) (universal_height (truncated_universal h (n+1) fits))

end UniversalHeight
