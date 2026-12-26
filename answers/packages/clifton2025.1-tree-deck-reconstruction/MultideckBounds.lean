module
public import Multideck
public import Witness
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

theorem combine_comm (x y:Series) : combine x y=combine y x := by rw [combine,combine,add_comm x y,mix_comm]

theorem host_invariant {A B:Tree} (eq:code A=code B) : profile A=profile B := by
  induction A generalizing B with
  | leaf=>cases B with
    | leaf=>rfl
    | node a b=>exact ((fork_pos ..).ne eq).elim
  | node a b ia ib=>cases B with
    | leaf=>exact ((fork_pos ..).ne' eq).elim
    | node c d=>
      simp only [profile_combine]
      rcases fork_inj eq with ⟨l,r⟩|⟨l,r⟩
      · rw [ia l,ib r]
      · rw [ia l,ib r,combine_comm]

theorem van_agree {d k:ℕ} {A B:Tree} (h:Vanish d (profile B-profile A)) (lt:k<d) : SameMulti k A B := by
  intro t sz;have eq:=h t (sz ▸ lt)
  simp only [profile,Pi.sub_apply,sub_eq_zero,Int.natCast_inj] at eq
  exact eq.symm

def family : ℕ→Tree×Tree
  | 0=>(cat 3,balancedFour)
  | j+1=>let (A,B):=family j; (mixedPair A B,splitPair A B)

def detecting : ℕ→Tree
  | 0=>balancedFour
  | j+1=>.node .leaf (.node (detecting j) (detecting j))

def order (j:ℕ) := 5*2^j-1

theorem order_next (j:ℕ) : order (j+1)=2*order j+1 := by
  unfold order;rw [pow_succ];have:=Nat.two_pow_pos j;omega

theorem witness_size (j:ℕ) : leaves (detecting j)=order j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp only [detecting,leaves,ih,order_next];omega

theorem family_size (j:ℕ) : leaves (family j).1=4^(j+1) ∧ leaves (family j).2=4^(j+1) := by
  induction j with
  | zero=>decide
  | succ j ih=>obtain ⟨a,b⟩:=ih
               simp only [family,mixedPair,splitPair,leaves,a,b,pow_succ];omega

theorem seed_vanish : Vanish 4 (profile balancedFour-profile (cat 3)) := by
  have check : ∀ i:Fin 4,(shapes i).all
      (fun t=>multiplicity t balancedFour==multiplicity t (cat 3))=true:=by decide +kernel
  intro t sz
  obtain ⟨s,mem,eq⟩:=shapes_complete t
  have ok:=List.all_eq_true.mp (check ⟨leaves t,sz⟩) s mem
  change decide (_=_) = true at ok
  have es:=of_decide_eq_true ok
  simp only [profile,Pi.sub_apply,sub_eq_zero,Int.natCast_inj,multiplicity,eq] at es ⊢
  exact es

/-- The first distinguishing card of this actual pair has order 5·2^j−1. -/
theorem family_threshold (j:ℕ) :
    Vanish (order j) (profile (family j).2-profile (family j).1) ∧
    (profile (family j).2-profile (family j).1) (detecting j)≠0 := by
  induction j with
  | zero=>exact ⟨seed_vanish,by decide +kernel⟩
  | succ j ih=>
    obtain ⟨v,d⟩:=ih
    refine ⟨?_,?_⟩
    · rw [order_next];exact lift_vanish v
    · have big:2≤leaves (detecting j):=by rw [witness_size,order];have:=Nat.two_pow_pos j;omega
      exact lift_nonzero big (witness_size j ▸ v) d

def pad : ℕ→Tree→Tree | 0,H=>H | k+1,H=>.node .leaf (pad k H)

theorem pad_size (r:ℕ) (H:Tree) : leaves (pad r H)=leaves H+r := by
  induction r with
  | zero=>simp [pad]
  | succ r ih=>simp only [pad,leaves,ih];omega

theorem single_diff (A B:Tree) : profile (.node .leaf B)-profile (.node .leaf A)=
    (profile B-profile A)+mix (profile .leaf) (profile B-profile A) := by
  have h:=mix_right (profile .leaf) (profile B-profile A) (profile A)
  rw [sub_add_cancel] at h
  simp only [profile_node];rw [h];abel

theorem pad_vanish {k:ℕ} {A B:Tree} (v:Vanish k (profile B-profile A)) (r:ℕ) :
    Vanish k (profile (pad r B)-profile (pad r A)) := by
  induction r with
  | zero=>exact v
  | succ r ih=>
    rw [pad,pad,single_diff]
    exact ih.add (((Vanish.one _).mix ih).down (by omega))

theorem pad_code {A B:Tree} (r:ℕ) (eq:code (pad r A)=code (pad r B)) : code A=code B := by
  induction r with
  | zero=>exact eq
  | succ r ih=>
    apply ih
    rcases fork_inj eq with ⟨_,v⟩|⟨a,b⟩
    · exact v
    · exact b.trans a

/-- At every host size at least 4^(j+1), no sample size below the
indicated threshold reconstructs the multideck. -/
theorem multideck_lower (n k j:ℕ) (enough:4^(j+1)≤n) (small:k<order j) : ¬DeterminesMulti n k := by
  intro recon
  obtain ⟨s,t⟩:=family_size j
  obtain ⟨zero,nonzero⟩:=family_threshold j
  let r:=n-4^(j+1)
  have eq:=recon (pad r (family j).1) (pad r (family j).2)
    (by rw [pad_size,s];dsimp [r];omega) (by rw [pad_size,t];dsimp [r];omega)
    (van_agree (pad_vanish zero r) small)
  have same:=host_invariant (pad_code r eq)
  exact nonzero (by rw [same,sub_self];rfl)

theorem multideck_square_bound {n k:ℕ} (start:4≤n) (determines:DeterminesMulti n k) :
    25*n < 16*(k+1)^2 := by
  let j:=Nat.log 4 n-1
  have one:1≤Nat.log 4 n:=Nat.le_log_of_pow_le (by decide) (by simpa using start)
  have logarithm:Nat.log 4 n=j+1:=by dsimp [j];omega
  have fits:=Nat.pow_log_le_self 4 (show n≠0 by omega)
  have below:=Nat.lt_pow_succ_log_self (b:=4) (by decide) n
  rw [logarithm] at fits below
  have atLeast:order j≤k:=by by_contra! h;exact multideck_lower _ _ _ fits h determines
  have bound:5*2^j≤k+1:=by unfold order at atLeast;omega
  have square:=Nat.pow_le_pow_left bound 2
  have power: (2^j)^2=4^j:=by rw [←pow_mul,Nat.mul_comm, pow_mul];rfl
  rw [pow_succ,pow_succ] at below
  nlinarith only [below,square,power]

end TreeReconstruction
