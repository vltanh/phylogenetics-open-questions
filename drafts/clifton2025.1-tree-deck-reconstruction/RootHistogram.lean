module
public import Buckets
public import Sampling
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

/-- Occurrences of a particular shape as an immediate daughter of a card. -/
def childCount (t:Tree) : Tree→ℕ
  | .leaf=>0
  | .node a b=>(if code a=code t then 1 else 0)+(if code b=code t then 1 else 0)

def hist (t:Tree) (k:ℕ) (H:Tree) := ((layer H k).map (childCount t)).sum

theorem hist_eq {A B k} (h:SameMulti k A B) (t:Tree) : hist t k A=hist t k B := by
  apply layer_exchange h
  intro u v eq
  cases u with
  | leaf=>cases v with
    | leaf=>rfl
    | node a b=>exact ((fork_pos ..).ne eq).elim
  | node a b=>cases v with
    | leaf=>exact ((fork_pos ..).ne' eq).elim
    | node c d=>rcases fork_inj eq with ⟨x,y⟩|⟨x,y⟩ <;> simp [childCount,x,y,add_comm]

private def mass (xs:List Tree) (k:ℕ) (f:Tree→ℕ) :=
  (xs.map (fun s=>if leaves s=k then f s else 0)).sum

private theorem mass_filter (xs:List Tree) (k:ℕ) (f:Tree→ℕ) :
    mass xs k f=((xs.filter (fun s=>leaves s==k)).map f).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>by_cases eq:leaves a=k <;> simp_all [mass]

private theorem row_mass (a t:Tree) (ys:List Tree) (k:ℕ) (small:leaves t < k):
    mass (ys.map (fun b=>LeafGrowth.Tree.node a b)) k (childCount t) =
    (if code a=code t then orderCount ys (k-leaves t) else 0)+
    (if leaves a=k-leaves t then (ys.map code).count (code t) else 0) := by
  induction ys with
  | nil=>simp [mass,orderCount]
  | cons b ys ih=>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    change (if leaves (.node a b)=k then childCount t (.node a b) else 0)+
      mass _ k (childCount t)=_
    rw [ih]
    have countCons:orderCount (b::ys) (k-leaves t)=
        (if leaves b=k-leaves t then 1 else 0)+orderCount ys (k-leaves t):=by
      by_cases eq:leaves b=k-leaves t <;> simp [eq,orderCount,add_comm]
    rw [countCons]
    by_cases sameA:code a=code t <;> by_cases sameB:code b=code t <;>
      have aa:code a=code t → leaves a=leaves t:=code_size <;>
      have bb:code b=code t → leaves b=leaves t:=code_size <;>
      simp [childCount,leaves,sameA,sameB] at * <;>
      split_ifs <;> simp_all <;> omega

private theorem cross_mass (xs ys:List Tree) (t:Tree) (k:ℕ) (small:leaves t<k) :
    mass (joins xs ys) k (childCount t) =
      (xs.map code).count (code t)*orderCount ys (k-leaves t)+
      (ys.map code).count (code t)*orderCount xs (k-leaves t) := by
  induction xs with
  | nil=>simp [joins,mass,orderCount]
  | cons a xs ih=>
    have eq:mass (joins (a::xs) ys) k (childCount t)=
        mass (ys.map (fun b=>LeafGrowth.Tree.node a b)) k (childCount t) + mass (joins xs ys) k (childCount t):=by
      simp [joins,mass]
    rw [eq,row_mass _ _ _ _ small,ih]
    by_cases ca:code a=code t <;> by_cases sz:leaves a=k-leaves t <;>
       simp [orderCount,ca,sz] <;> ring

/-- The marginal by root daughter equals the two wholly-sampled branch
contributions and the two ways to sample that daughter across the host root. -/
theorem hist_node (t A B:Tree) (k:ℕ) (small:leaves t<k) :
    hist t k (.node A B)= hist t k A+hist t k B+
       (multiplicity t A*(leaves B).choose (k-leaves t)+
        multiplicity t B*(leaves A).choose (k-leaves t)) := by
  have eq (H):hist t k H=mass (sampled H) k (childCount t):=(mass_filter ..).symm
  have bin (H):orderCount (sampled H) (k-leaves t)=(leaves H).choose (k-leaves t):=
    layer_length H (by omega)
  simp only [eq,sampled]
  have ap (x y):mass (x++y) k (childCount t)=mass x k (childCount t)+mass y k (childCount t):=by simp [mass]
  rw [ap,ap,cross_mass _ _ _ _ small,bin,bin,sampled_codes,sampled_codes];rfl

theorem hist_bound (t:Tree) (k:ℕ) (H:Tree) (small:2*leaves t<k) :
    hist t k H≤(leaves H).choose k := by
  rw [←layer_length H (by omega),hist]
  have one (s:Tree) (size:leaves s=k) : childCount t s≤1 := by
    cases s with
    | leaf=>exact Nat.zero_le _
    | node a b=>
      simp only [leaves] at size;by_cases a':code a=code t <;> by_cases b':code b=code t <;>
       simp_all [childCount]
      have:=code_size a';have:=code_size b';omega
  have aux (xs:List Tree) (all:∀s∈xs,leaves s=k) : (xs.map (childCount t)).sum≤xs.length:=by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>
      have u:=one a (all a List.mem_cons_self)
      have v:=ih (fun z m=>all z (List.mem_cons_of_mem _ m))
      simp only [List.length_cons,List.map_cons,List.sum_cons];omega
  exact aux _ (fun s m=>beq_iff_eq.mp (List.mem_filter.mp m).2)

theorem hist_zero {k:ℕ} {H:Tree} (tooLarge:leaves H<k) (t:Tree) : hist t k H=0 := by
  have len:=layer_length H (show 0<k by omega)
  rw [Nat.choose_eq_zero_of_lt tooLarge] at len
  simp [hist,List.length_eq_zero_iff.mp len]

theorem full_shape {t H:Tree} (e:Emb t H) (size:leaves t=leaves H) : code t=code H := by
  induction e with
  | leaf H=>
    cases H with
    | leaf=>rfl
    | node A B=>have:=leaves_pos A;have:=leaves_pos B;simp only [leaves] at size;omega
  | @left t A B h ih=>have:=h.leaves_le;have:=leaves_pos B;simp only [leaves] at size;omega
  | @right t A B h ih=>have:=h.leaves_le;have:=leaves_pos A;simp only [leaves] at size;omega
  | branch ha hb ia ib=>simp only [leaves] at size;have:=ha.leaves_le;have:=hb.leaves_le
                        simp only [code,ia (by omega),ib (by omega)]
  | flip ha hb ia ib=>simp only [leaves] at size;have:=ha.leaves_le;have:=hb.leaves_le
                      simp only [code,ia (by omega),ib (by omega),fork_comm]

theorem self_positive (t:Tree) : 0<multiplicity t t := (positive_iff ..).mpr (self_emb t)

end TreeReconstruction
