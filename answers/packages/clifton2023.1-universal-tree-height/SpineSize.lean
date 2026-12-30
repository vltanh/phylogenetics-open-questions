module
public import DyadicSpine

@[expose] public section
namespace UniversalHeight
open LeafGrowth

/-- The side trees on consecutive positions of the spine. -/
def sideSum (f:ℕ→ℕ) (p k:ℕ) := ∑ i∈Finset.range k, f (p+i+1)

theorem chain_size (f:ℕ→Tree) (p k:ℕ) : leaves (chain f p k)=1+sideSum (fun i=>leaves (f i)) p k := by
  induction k generalizing p with
  | zero=>simp [chain,leaves,sideSum]
  | succ k ih=>
    rw [chain,leaves,ih];unfold sideSum;rw [Finset.sum_range_succ']
    simp only [Nat.add_zero];simp_rw [show ∀ i,p+(i+1)+1=(p+1)+i+1 by omega];omega

private theorem divide (f:ℕ→ℕ) (h:ℕ) :
    sideSum f 0 (2^(h+1)-1) = sideSum f 0 (2^h-1)+f (2^h)+sideSum f (2^h) (2^h-1) := by
  have p:=Nat.two_pow_pos h
  have cut:2^(h+1)-1=(2^h-1+1)+(2^h-1):=by rw [pow_succ];omega
  unfold sideSum
  rw [cut,Finset.sum_range_add,Finset.sum_range_succ]
  simp [show 2^h-1+1=2^h by omega]

def rawMass (h:ℕ) := sideSum (fun i=>leaves (host (raw h i))) 0 (2^h-1)
def sideMass (h:ℕ) := sideSum (fun i=>leaves (host (side h i))) 0 (2^h-1)

theorem host_mass (h:ℕ) : leaves (host h)=1+sideMass h := by
  cases h with
  | zero=>simp [host,leaves,sideMass,sideSum]
  | succ h=>rw [host,chain_size];rfl

theorem masses (h:ℕ) :
    rawMass (h+1)=rawMass h+leaves (host (h+1))+rawMass h ∧
    sideMass (h+1)=rawMass h+leaves (host h)+sideMass h := by
  have l (s:ℕ→ℕ) (eq:∀ i,i < 2^h → s i=raw h i) :
      sideSum (fun i=>leaves (host (s i))) 0 (2^h-1)=rawMass h := by
    unfold sideSum rawMass
    apply Finset.sum_congr rfl;intro i hi
    have u:=Finset.mem_range.mp hi;simp only [zero_add];rw [eq];omega
  have r (s v:ℕ→ℕ) (eq:∀ i,2^h < i → s i=v (i-2^h)) :
      sideSum (fun i=>leaves (host (s i))) (2^h) (2^h-1)=sideSum (fun i=>leaves (host (v i))) 0 (2^h-1) := by
    unfold sideSum;apply Finset.sum_congr rfl;intro i _
    dsimp only;rw [eq (2^h+i+1) (by omega),show 2^h+i+1-2^h=i+1 by omega,Nat.zero_add]
  constructor
  · change sideSum _ _ _=_
    rw [divide,l (raw (h+1)) (by intro i hi;simp [raw,hi]),r (raw (h+1)) (raw h) (by intro i hi;simp [raw,show ¬i < 2^h by omega,show i≠2^h by omega])]
    simp [raw,rawMass]
  · change sideSum _ _ _=_
    rw [divide,l (side (h+1)) (by intro i hi;simp [side,hi]),r (side (h+1)) (side h) (by intro i hi;simp [side,show ¬i < 2^h by omega,show i≠2^h by omega])]
    simp [side,sideMass]

theorem host_size (h:ℕ) : 3*leaves (host h)=4^h+2 := by
  suffices ∀ k,3*leaves (host k)=4^k+2 ∧ rawMass k+2=2*leaves (host k) from (this h).1
  intro k
  induction k with
  | zero=>simp [host,leaves,rawMass,sideSum]
  | succ k ih=>
    obtain ⟨a,b⟩:=masses k
    have c:=host_mass k;have d:=host_mass (k+1)
    rw [pow_succ];omega

theorem universal_height_width (n h:ℕ) (fits:n+1≤2^h) :
    ∃ T, Universal (n+1) T ∧ height T=n ∧ 3*leaves T≤4^h+2 := by
  refine ⟨clip n (host h),truncated_universal h (n+1) fits,exact_height h n fits,?_⟩
  have:=clip_leaves n (host h);have:=host_size h;omega

end UniversalHeight
