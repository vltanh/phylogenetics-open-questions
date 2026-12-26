module
public import Finite
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A pair of hosts first separated by the indicated k-leaf test shape. -/
structure Collision (m k:ℕ) where
  A : Tree
  B : Tree
  p : Tree
  sizeA : leaves A=m
  sizeB : leaves B=m
  sizeP : leaves p=k
  branching : 2≤k
  agree : Vanish k (profile B-profile A)
  detect : (profile B-profile A) p≠0

def Collision.lift {m k} (s:Collision m k) : Collision (m*4) (2*k+1) where
  A := mixedPair s.A s.B
  B := splitPair s.A s.B
  p := .node .leaf (.node s.p s.p)
  sizeA := by simp [mixedPair,leaves,s.sizeA,s.sizeB];omega
  sizeB := by simp [splitPair,leaves,s.sizeA,s.sizeB];omega
  sizeP := by simp [leaves,s.sizeP];omega
  branching := by have:=s.branching;omega
  agree := lift_vanish s.agree
  detect := lift_nonzero (by rw [s.sizeP];exact s.branching) (by rw [s.sizeP];exact s.agree) s.detect

def Collision.iter {m k} (s:Collision m k) (j:ℕ) :
    Collision (m*4^j) ((k+1)*2^j-1) := by
  induction j with
  | zero=>simpa using s
  | succ j ih=>
    have pos:0<(k+1)*2^j:=Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    have size : (k+1)*2^(j+1)-1=2*((k+1)*2^j-1)+1 := by rw [pow_succ,←Nat.mul_assoc];omega
    rw [size,pow_succ,←Nat.mul_assoc];exact ih.lift

theorem Collision.bound {m k n i:ℕ} (s:Collision m k) (j:ℕ) (fits:m*4^j≤n)
    (recon:DeterminesMulti n i) : (k+1)*2^j ≤ i+1 := by
  by_contra! small
  let S:=s.iter j
  let padN:=n-m*4^j
  have ha:leaves (pad padN S.A)=n:=by rw [pad_size,S.sizeA];dsimp [padN];omega
  have hb:leaves (pad padN S.B)=n:=by rw [pad_size,S.sizeB];dsimp [padN];omega
  have eq:=recon _ _ ha hb (van_agree (pad_vanish S.agree padN) (by omega))
  have same:=host_invariant (pad_code padN eq)
  exact S.detect (by rw [same,sub_self];rfl)

def seedCheck (A B p:Tree) : Bool :=
  ((List.range (leaves p)).all fun i=>(shapes i).all fun t=>Finite.count A t==Finite.count B t)
    && (Finite.count A p != Finite.count B p)

def checkedSeed {m k:ℕ} (A B p:Tree) (x:leaves A=m) (y:leaves B=m) (z:leaves p=k) (high:2≤k)
    (ok:seedCheck A B p=true) : Collision m k := by
  simp only [seedCheck,Bool.and_eq_true,bne_iff_ne] at ok
  refine ⟨A,B,p,x,y,z,high,?_,?_⟩
  · intro t ht
    obtain ⟨u,mem,eq⟩:=shapes_complete t
    have q:=List.all_eq_true.mp (List.all_eq_true.mp ok.1 (leaves t) (List.mem_range.mpr (z ▸ ht))) u mem
    have h:=beq_iff_eq.mp q
    simp only [Finite.count_eq,multiplicity] at h
    simp [profile,multiplicity,eq,h]
  · simp only [Finite.count_eq] at ok
    simp [profile,sub_eq_zero,Ne.symm ok.2]

def catN (n:ℕ) := cat (n-1)
def leaf := LeafGrowth.Tree.leaf
def ch := cherry
def pair4 := LeafGrowth.Tree.node ch ch

def seed4 : Collision 4 4 :=
  checkedSeed (catN 4) pair4 pair4 rfl rfl rfl (by decide) (by decide +kernel)
def seed8 : Collision 8 5 :=
  checkedSeed (.node leaf (.node (catN 3) (catN 4)))
    (.node ch (.node leaf (.node ch (catN 3)))) (catN 5) rfl rfl rfl (by decide) (by decide +kernel)
def seed9 : Collision 9 6 :=
  checkedSeed (.node (catN 4) (.node leaf pair4)) (.node pair4 (catN 5))
    (catN 6) rfl rfl rfl (by decide) (by decide +kernel)
def seed14 : Collision 14 7 :=
  checkedSeed (.node (.node leaf (.node ch pair4)) (.node ch (catN 5)))
    (.node (.node ch (.node leaf pair4)) (.node leaf (.node ch (catN 4))))
    (.node leaf (.node ch (catN 4))) rfl rfl rfl (by decide) (by decide +kernel)

/-- The six multiplicities in the finite seed table. -/
theorem seed_coefficients :
    multiplicity seed8.p seed8.A=20 ∧ multiplicity seed8.p seed8.B=26 ∧
    multiplicity seed9.p seed9.A=0 ∧ multiplicity seed9.p seed9.B=4 ∧
    multiplicity seed14.p seed14.A=35 ∧ multiplicity seed14.p seed14.B=36 := by
  simp only [←Finite.count_eq]
  decide +kernel

/-- Four certified seeds at different orders cover the gaps between powers of four. -/
theorem multideck_square_improved {n i:ℕ} (start:4≤n) (recon:DeterminesMulti n i) :
    25*n<8*(i+1)^2 := by
  let j:=Nat.log 4 n-1
  have one:1≤Nat.log 4 n:=Nat.le_log_of_pow_le (by decide) (by simpa using start)
  have logarithm:Nat.log 4 n=j+1:=by dsimp [j];omega
  have fits:=Nat.pow_log_le_self 4 (show n≠0 by omega)
  have below:=Nat.lt_pow_succ_log_self (b:=4) (by decide) n
  rw [logarithm,pow_succ] at fits
  rw [logarithm,pow_succ,pow_succ] at below
  have power:(2^j)^2=4^j:=by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl
  by_cases s8:8*4^j≤n
  · by_cases s9:9*4^j≤n
    · by_cases s14:14*4^j≤n
      · have sq:=Nat.pow_le_pow_left (seed14.bound j s14 recon) 2
        nlinarith only [sq,below,power]
      · have sq:=Nat.pow_le_pow_left (seed9.bound j s9 recon) 2
        push Not at s14;nlinarith only [sq,s14,power]
    · have sq:=Nat.pow_le_pow_left (seed8.bound j s8 recon) 2
      push Not at s9;nlinarith only [sq,s9,power]
  · have sq:=Nat.pow_le_pow_left (seed4.bound j (by omega) recon) 2
    push Not at s8;nlinarith only [sq,s8,power]

end TreeReconstruction
