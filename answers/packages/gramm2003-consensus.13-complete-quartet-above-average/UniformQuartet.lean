module
public import QuartetTrees

@[expose] public section
namespace CompleteQuartets
open Finset

namespace Relabelling
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def rename (e : X≃Y) : Tree X→Tree Y
  | .leaf x => .leaf (e x)
  | .fork a b => .fork (rename e a) (rename e b)

@[simp] theorem leaves_rename (e:X≃Y) (t:Tree X) : leaves (rename e t)=(leaves t).map e.toEmbedding := by
  induction t with
  | leaf x => simp [rename,leaves]
  | fork a b ih jh => simp [rename,leaves,ih,jh,Finset.map_union]

theorem proper_rename (e:X≃Y) (t:Tree X) (h:Proper t) : Proper (rename e t) := by
  induction t with
  | leaf => trivial
  | fork a b ih jh =>
    exact ⟨ih h.1,jh h.2.1,by simpa using h.2.2⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem cut_map (q:Vote X) (e:X≃Y) (S:Finset X) :
    cut (S.map e.toEmbedding) (q.trans e.toEmbedding) ↔ cut S q := by simp [cut]

theorem shows_rename (q:Vote X) (e:X≃Y) (t:Tree X) :
    shows (q.trans e.toEmbedding) (rename e t) ↔ shows q t := by
  induction t with
  | leaf x => simp [rename,shows,cut]
  | fork a b ih jh => simp only [rename,shows,leaves_rename,←Finset.map_union,cut_map,ih,jh]

def partner (j:Fin 3) : Fin 4 := ⟨j.val+1,by omega⟩
def twist (q:Vote X) (j:Fin 3) : Vote X := (Equiv.swap 1 (partner j)).toEmbedding.trans q
def mask (S:Finset X) (q:Vote X) := univ.filter (fun i=>q i∈S)
def orientations (A:Finset (Fin 4)) : Finset (Fin 3) := univ.filter fun j=>
  (A={0,partner j} ∨ A=univ\{0,partner j})

private def good (A:Finset (Fin 4)) (H:Finset (Fin 3)) :=
  if A.card≤1 then H=∅ else if A.card=2 then H=orientations A else H.card=1

private instance (A : Finset (Fin 4)) (H : Finset (Fin 3)) : Decidable (good A H) := by
  unfold good; split_ifs <;> infer_instance

private theorem leaf_good (A:Finset (Fin 4)) (h:A.card≤1) : good A (orientations A) := by
  revert A; decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem combine_good (A B:Finset (Fin 4)) (H J:Finset (Fin 3))
    (dis:Disjoint A B) (ga:good A H) (gb:good B J) :
    good (A∪B) (orientations (A∪B)∪H∪J) := by
  revert A B H J
  decide +kernel

private theorem two_two (A:Finset (Fin 4)) (j:Fin 3) :
    j∈orientations A ↔ cut A ((Equiv.swap 1 (partner j)).toEmbedding) := by
  revert A j; unfold cut; decide +kernel

private theorem mask_cut (S:Finset X) (q:Vote X) (j:Fin 3) :
    j∈orientations (mask S q) ↔ cut S (twist q j) := by rw [two_two]; simp [cut,mask,twist]

private def hits (q:Vote X) : Tree X→Finset (Fin 3)
  | .leaf x => orientations (mask {x} q)
  | .fork a b => orientations (mask (leaves a∪leaves b) q) ∪ hits q a ∪ hits q b

private theorem hits_iff (t:Tree X) (q:Vote X) (j:Fin 3) :
    j∈hits q t ↔ shows (twist q j) t := by
  induction t with
  | leaf => exact mask_cut ..
  | fork a b ih jh => simp only [hits,mem_union,mask_cut,ih,jh,shows,or_assoc]

private theorem tree_good (t:Tree X) (q:Vote X) (ht:Proper t) : good (mask (leaves t) q) (hits q t) := by
  induction t with
  | leaf x =>
    apply leaf_good
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact q.injective ((mem_singleton.mp (mem_filter.mp hi).2).trans (mem_singleton.mp (mem_filter.mp hj).2).symm)
  | fork a b ih jh =>
    have eq : mask (leaves a∪leaves b) q=mask (leaves a) q ∪ mask (leaves b) q := by
      ext i; simp [mask]
    simp only [leaves,hits,eq]
    apply combine_good _ _ _ _ _ (ih ht.1) (jh ht.2.1)
    exact disjoint_left.mpr (fun i hi hj=>disjoint_left.mp ht.2.2
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)

attribute [local instance] Classical.propDecidable

/-- Of the three possible quartet resolutions precisely one is displayed. -/
theorem matching_count [Fintype X] (t:Tree X) (ht:Proper t) (full:leaves t=univ) (q:Vote X) :
    ∑ j:Fin 3, (if shows (twist q j) t then 1 else 0 : ℕ)=1 := by
  classical
  have M : mask (leaves t) q=univ := by simp [mask,full]
  have h:=tree_good t q ht
  rw [M] at h
  change (hits q t).card=1 at h
  simpa only [←hits_iff,Finset.sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using
    (show (hits q t).card=1 from h)

private def shift (q:Vote X) (j:Fin 3) : Equiv.Perm X := Equiv.swap (q 1) (q (partner j))

private theorem twist_eq (q:Vote X) (j:Fin 3) : twist q j=q.trans (shift q j).toEmbedding := by
  ext i
  exact q.injective.map_swap 1 (partner j) i

/-- Uniformly permuting the four taxa of a prescribed vote across a fixed
labelled binary tree gives its requested quartet with probability exactly 1/3. -/
theorem permuted_vote [Fintype X] (t:Tree X) (ht:Proper t) (full:leaves t=univ) (q:Vote X) :
    3*(∑ e:Equiv.Perm X, if shows (q.trans e.toEmbedding) t then 1 else 0 : ℕ)
      = Fintype.card (Equiv.Perm X) := by
  classical
  let f (e:Equiv.Perm X) := if shows (q.trans e.toEmbedding) t then (1:ℕ) else 0
  have one (e : Equiv.Perm X) := matching_count t ht full (q.trans e.toEmbedding)
  have terms (j : Fin 3) :
      (∑ e:Equiv.Perm X, if shows (twist (q.trans e.toEmbedding) j) t then 1 else 0 : ℕ) = ∑ e,f e := by
    let r := shift q j
    let perm : Equiv.Perm (Equiv.Perm X) := Equiv.mulRight r
    rw [←Equiv.sum_comp perm f]
    apply sum_congr rfl
    intro e _
    have eq : twist (q.trans e.toEmbedding) j = q.trans (perm e).toEmbedding := by
      ext i
      change e (q (Equiv.swap 1 (partner j) i))=e (r (q i))
      exact congrArg e (q.injective.map_swap ..)
    rw [eq]
  have total := sum_congr (s₁:=@univ (Equiv.Perm X) _) rfl (fun e _=>one e)
  rw [Finset.sum_comm] at total
  simpa only [terms,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id,f] using total

theorem relabel_score [Fintype X] (B:Complete X) (t:Tree X) (ht:Proper t) (full:leaves t=univ) :
    3*(∑ e:Equiv.Perm X, score B (some (rename e.symm t))) =
      (Fintype.card (Equiv.Perm X))*B.rows.card := by
  classical
  have num (e:Equiv.Perm X) : score B (some (rename e.symm t)) =
      ∑ q∈B.rows, if shows (q.trans e.toEmbedding) t then 1 else 0 := by
    unfold score
    rw [sum_boole]
    congr 1
    apply filter_congr
    intro q _
    have transport := shows_rename (q.trans e.toEmbedding) e.symm t
    have eq : (q.trans e.toEmbedding).trans e.symm.toEmbedding=q := by ext; simp
    rwa [eq] at transport
  simp_rw [num]
  rw [Finset.sum_comm,Finset.mul_sum]
  simp only [permuted_vote t ht full,sum_const,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id]

end Relabelling
end CompleteQuartets
