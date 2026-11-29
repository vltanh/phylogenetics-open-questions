module
public import RootHistogram
public import MultideckBounds
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

private theorem across {x y a b : Tree} {k : ℕ} (e : Emb (.node x y) (.node a b))
    (sz : leaves (.node x y) = k) (la : leaves a < k) (lb : leaves b < k) :
    (Emb x a ∧ Emb y b) ∨ (Emb x b ∧ Emb y a) := by
  cases e with
  | left h=>have := h.leaves_le; omega
  | right h=>have := h.leaves_le; omega
  | branch hx hy=>exact .inl ⟨hx,hy⟩
  | flip hy hx=>exact .inr ⟨hx,hy⟩

private theorem visible {a b : Tree} {k : ℕ} (room : leaves a < k) (bound : k ≤ leaves a+leaves b) :
    ∃ t, leaves (.node a t)=k ∧ Emb (.node a t) (.node a b) := by
  obtain ⟨t,st,h⟩ := select_order b (show 0 < k-leaves a by omega) (by omega)
  exact ⟨t,by simp only [leaves,st];omega,.branch (self_emb _) h⟩

private theorem swap_host {A B t : Tree} : Emb t (.node A B) ↔ Emb t (.node B A) := by
  have s : code (.node A B)=code (.node B A) := fork_comm .. 
  have e:=congrFun (host_invariant s) t
  simp only [profile,Int.natCast_inj] at e
  rw [←positive_iff,←positive_iff,e]

private theorem seen_there {A B C D : Tree} {k : ℕ}
    (eq : SameSet k (.node A B) (.node C D)) (a : leaves A < k)
    (n : k ≤ leaves A+leaves B) (c : leaves C < k) (d : leaves D < k) :
    Emb A C ∨ Emb A D := by
  obtain ⟨t,sz,hit⟩:=visible a n
  exact (across ((eq _ sz).mp hit) sz c d).imp And.left And.left

/-- With d missing leaves, two separated daughter sizes or a tie determine
the entire host from the ordinary deck if even the smaller daughter has d+2 leaves. -/
theorem ordinary_root_reconstruct {n k d : ℕ} {A B : Tree} (sz : leaves A+leaves B=n)
    (budget : n=k+d) (sorted : leaves A≤leaves B) (room : d+2≤leaves A)
    (gap : leaves A=leaves B ∨ leaves A+d<leaves B) {H : Tree}
    (sh : leaves H=n) (obs : SameSet k (.node A B) H) : code (.node A B)=code H := by
  have prove (C D : Tree) (total : leaves C+leaves D=n) (ordered : leaves C≤leaves D)
      (eq : SameSet k (.node A B) (.node C D)) : code (.node A B)=code (.node C D) := by
    have sk : 2≤k := by omega
    have small : leaves D<k-1 := by
      by_contra! big
      obtain ⟨v,sv,ev⟩:=select_order D (show 0<k-1 by omega) big
      have size : leaves (.node .leaf v)=k := by simp [leaves,sv];omega
      have h:=across ((eq _ size).mpr (.branch (.leaf _) ev)) size (by omega) (by omega)
      rcases h with h|h <;> have:=h.2.leaves_le <;> omega
    have swapL : SameSet k (.node B A) (.node C D) := fun t ht=>swap_host.symm.trans (eq t ht)
    have swapR : SameSet k (.node D C) (.node A B) := fun t ht=>swap_host.symm.trans (eq t ht).symm
    have fA:=seen_there eq (by omega) (by omega) (by omega) (by omega)
    have fB:=seen_there swapL (by omega) (by omega) (by omega) (by omega)
    have fC:=seen_there (fun t ht=>(eq t ht).symm) (by omega) (by omega) (by omega) (by omega)
    have fD:=seen_there swapR (by omega) (by omega) (by omega) (by omega)
    have bd : leaves B=leaves D := by rcases fB with x|x <;> rcases fD with y|y <;>
                                        have:=x.leaves_le <;> have:=y.leaves_le <;> omega
    have ac : leaves A=leaves C := by omega
    rcases gap with tie|far
    · have g {s t:Tree} (e:Emb s t) (q:leaves s=leaves t) := full_shape e q
      have ha:=fA.imp (g · (by omega)) (g · (by omega))
      have hb:=fB.imp (g · (by omega)) (g · bd)
      have hc:=fC.imp (g · (by omega)) (g · (by omega))
      have hd:=fD.imp (g · (by omega)) (g · (by omega))
      have pairs : (code A=code C ∧ code B=code D) ∨ (code A=code D ∧ code B=code C) := by grind
      rcases pairs with p|p <;> simp only [code,p.1,p.2,fork_comm (code D) (code C)]
    · have cb : code B=code D := by
        rcases fB with h|h
        · have:=h.leaves_le;omega
        · exact full_shape h bd
      obtain ⟨t,size,hit⟩:=visible (show leaves A<k by omega) (show k≤leaves A+leaves B by omega)
      have forced:=across ((eq _ size).mp hit) size (by omega) (by omega)
      rcases forced with q|q
      · simp only [code,full_shape q.1 ac,cb]
      · have:=q.2.leaves_le;simp only [leaves] at size;omega
  cases H with
  | leaf=>simp only [leaves] at sh;omega
  | node C D=>
    rcases le_total (leaves C) (leaves D) with h|h
    · exact prove C D sh h obs
    · have s:=prove D C (by simp only [leaves] at sh;omega) h (fun t ht=>(obs t ht).trans swap_host)
      simpa only [code,fork_comm (code D) (code C)] using s

end TreeReconstruction
