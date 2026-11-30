module
public import UniversalHeight
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

/-- One copy for each nonempty subset of leaves, with restrictions coded
by their unordered daughter shapes. -/
def cross (A B : List ℕ) := A.flatMap fun a => B.map (fork a)
def cards : Tree→List ℕ
  | .leaf=>[0]
  | .node A B=>cards A ++ cards B ++ cross (cards A) (cards B)

def multiplicity (t H:Tree) := (cards H).count (code t)
/-- Indistinguishability using the ordinary (set-valued) or multiplicity
observations of every card of size exactly k. -/
def SameSet (k:ℕ) (A B:Tree) := ∀t:Tree,leaves t=k → (Emb t A ↔ Emb t B)
def SameMulti (k:ℕ) (A B:Tree) := ∀t:Tree,leaves t=k → multiplicity t A=multiplicity t B

def DeterminesSet (n k:ℕ) := ∀A B:Tree,leaves A=n → leaves B=n → SameSet k A B → code A=code B
def DeterminesMulti (n k:ℕ) := ∀A B:Tree,leaves A=n → leaves B=n → SameMulti k A B → code A=code B

theorem code_size {S T:Tree} (eq:code S=code T) : leaves S=leaves T := by
  induction S generalizing T with
  | leaf=>cases T with
    | leaf=>rfl
    | node a b=>exact ((fork_pos ..).ne' (show fork (code a) (code b)=0 from eq.symm)).elim
  | node a b ia ib=>cases T with
    | leaf=>exact ((fork_pos ..).ne' eq).elim
    | node c d=>
      rcases fork_inj eq with ⟨l,r⟩|⟨l,r⟩
      · simp only [leaves,ia l,ib r]
      · simp only [leaves,ia l,ib r,Nat.add_comm]

theorem mem_cards (H:Tree) (v:ℕ) : v∈cards H ↔ v∈deck H := by
  induction H generalizing v with
  | leaf=>simp [cards,deck]
  | node a b ia ib=>
    simp only [cards,List.mem_append,cross,List.mem_flatMap,List.mem_map,deck,mem_merge]
    simp only [ia,ib];tauto

theorem positive_iff (t H:Tree) : 0<multiplicity t H ↔ Emb t H := by
  rw [multiplicity,List.count_pos_iff,mem_cards,emb_iff]

private theorem fork_eq_iff {a b x y:ℕ} : fork x y=fork a b ↔
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  refine ⟨fork_inj,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  · exact fork_comm .. 

private theorem row_count (x a b:ℕ) (ys:List ℕ) :
    (ys.map (fork x)).count (fork a b) =
    if a=b then (if x=a then ys.count a else 0)
    else (if x=a then ys.count b else 0)+(if x=b then ys.count a else 0) := by
  induction ys with
  | nil=>simp
  | cons y ys ih=>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih,fork_eq_iff]
    split_ifs <;> simp_all

theorem cross_tip (xs ys:List ℕ) : (cross xs ys).count 0=0 := by
  apply List.count_eq_zero.mpr
  simp only [cross,List.mem_flatMap,List.mem_map,not_exists,not_and]
  intro a _ b _;exact (fork_pos ..).ne'

theorem cross_join (xs ys:List ℕ) (a b:ℕ) :
    (cross xs ys).count (fork a b) =
    if a=b then xs.count a*ys.count a else xs.count a*ys.count b + xs.count b*ys.count a := by
  induction xs with
  | nil=>simp [cross]
  | cons x xs ih=>
    simp only [cross,List.flatMap_cons,List.count_append,row_count,List.count_cons,beq_iff_eq]
    change _+(cross xs ys).count _=_
    rw [ih]
    split_ifs <;> simp_all <;> ring

/-- Series of multiplicities indexed by card shape. -/
abbrev Series := Tree→ℤ
def profile (H:Tree) : Series := fun t=>multiplicity t H

/-- Both branches of the host supply a nonempty sample. When the daughters
have the same shape, their assignment to the host is counted exactly once. -/
def mix (F G:Series) : Series
  | .leaf=>0
  | .node a b=>if code a=code b then F a*G a else F a*G b+F b*G a

theorem profile_node (A B:Tree) : profile (.node A B)=profile A+profile B+mix (profile A) (profile B) := by
  funext t
  cases t with
  | leaf=>simp [profile,multiplicity,cards,cross_tip,code,mix]
  | node a b=>
    simp only [profile,multiplicity,cards,List.count_append,code,cross_join,mix,Pi.add_apply]
    split_ifs <;> push_cast <;> ring

end TreeReconstruction
