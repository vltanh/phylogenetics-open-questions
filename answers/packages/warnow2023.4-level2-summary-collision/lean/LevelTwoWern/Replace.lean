module
public import LevelTwoWern.Scaffold
public import LevelTwoWern.Validity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation

namespace Replacement

lemma backbone_symm {N : Network} {x y : ℕ} (e : BackboneAdj N x y) :
    BackboneAdj N y x := by
  obtain ⟨hx,hy,ne,edge⟩ := e
  exact ⟨hy,hx,ne.symm,edge.elim (fun g => .inr (.inl g))
    (fun h => h.elim Or.inl (fun g => .inr (.inr g.symm)))⟩

lemma backbone_uadj {N : Network} {x y : ℕ} (e : BackboneAdj N x y) :
    UAdj N x y := by
  refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
  rcases e.2.2.2 with g | g | ⟨p,q⟩
  · exact .inl (.inl (mem_union_left _ g))
  · exact .inl (.inr (mem_union_left _ g))
  · exact .inr ⟨.inr (mem_union_left _ p),.inl (mem_union_left _ q)⟩

lemma backbone_path (N : Network) (v : Valid N) (x y : ℕ)
    (hx : x ∈ N.vertices.erase N.root) (hy : y ∈ N.vertices.erase N.root) :
    ReflTransGen (BackboneAdj N) x y := by
  have gen := @vgen N v
  obtain ⟨_,_,_,_,_,_,parents,_,_,_,time,inc,_⟩ := v
  have up (k : ℕ) (u : ℕ) (hu : u ∈ N.vertices.erase N.root) (hk : time u < k) :
      ∃ z, (N.root,z) ∈ N.genetic ∧ z ∈ N.vertices.erase N.root ∧
        ReflTransGen (BackboneAdj N) u z := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      obtain ⟨w,hw,_⟩ := parents u hu
      by_cases hr : w = N.root
      · subst w
        exact ⟨u,hw,hu,.refl⟩
      have vw := mem_erase.mpr ⟨hr,(gen hw).1⟩
      obtain ⟨z,root,vz,path⟩ := ih w vw
        (lt_of_lt_of_le (inc (w,u) hw) (Nat.lt_succ_iff.mp hk))
      exact ⟨z,root,vz,path.head ⟨hu,vw,(gen hw).2.2.symm,.inr (.inl hw)⟩⟩
  obtain ⟨u,ru,vu,p⟩ := up _ x hx (Nat.lt_succ_self _)
  obtain ⟨w,rw,vw,q⟩ := up _ y hy (Nat.lt_succ_self _)
  have back {a b : ℕ} (h : ReflTransGen (BackboneAdj N) a b) :
      ReflTransGen (BackboneAdj N) b a := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (backbone_symm e)
  refine p.trans (ReflTransGen.trans ?_ (back q))
  by_cases h : u = w
  · subst w
    exact .refl
  · exact .single ⟨vu,vw,h,.inr (.inr ⟨ru,rw⟩)⟩

lemma simple_path {r : ℕ → ℕ → Prop} {x y : ℕ} (p : ReflTransGen r x y) :
    ∃ l : List ℕ, (l ++ [y]).head? = some x ∧ (l ++ [y]).Nodup ∧
      (l ++ [y]).IsChain r := by
  induction p with
  | refl => exact ⟨[],rfl,by simp,List.isChain_singleton _⟩
  | @tail u w _ e ih =>
    obtain ⟨l,hd,nd,path⟩ := ih
    by_cases h : w ∈ l ++ [u]
    · obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp h
      rw [eq] at hd nd path
      refine ⟨s,?_,?_,(List.isChain_split.mp path).1⟩
      · cases s <;> exact hd
      · exact nd.sublist ((List.singleton_sublist.mpr (List.mem_cons_self (a := w) (l := t))).append_left s)
    · refine ⟨l ++ [u],?_,?_,?_⟩
      · rw [List.head?_append_of_ne_nil _ (by simp)]
        exact hd
      · exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨h,nd⟩)
      · rw [List.append_assoc]
        exact List.isChain_split.mpr ⟨path,List.isChain_cons_cons.mpr ⟨e,List.isChain_singleton _⟩⟩

lemma rotate_cycle {N : Network} {a b : ℕ} {t : List ℕ} (h : Cycle N (a :: b :: t)) :
    Cycle N ((b :: t) ++ [a]) := by
  obtain ⟨x,s,eq,len,nd,path⟩ := h
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  refine ⟨b,t ++ [a],rfl,?_,List.nodup_append_comm.mpr nd,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
    omega
  · obtain ⟨e,p⟩ := List.isChain_cons_cons.mp path
    rw [List.append_assoc]
    exact List.isChain_split.mpr ⟨p,List.isChain_cons_cons.mpr ⟨e,List.isChain_singleton _⟩⟩

private lemma prefix_chain {N : Network} {x : ℕ} (s t : List ℕ)
    (cycle : Cycle N ((x :: s) ++ t)) (p : (x :: s).IsChain (BackboneAdj N)) :
    (x :: s).IsChain (fun u w => BackboneAdj N u w ∧ InCycle N u w) := by
  induction s generalizing x t with
  | nil => exact List.isChain_singleton _
  | cons y s ih =>
    obtain ⟨e,rest⟩ := List.isChain_cons_cons.mp p
    refine List.isChain_cons_cons.mpr ⟨⟨e,s ++ t,cycle⟩,ih (t ++ [x]) ?_ rest⟩
    have c : Cycle N (((y :: s) ++ t) ++ [x]) := rotate_cycle cycle
    rwa [List.append_assoc] at c

private lemma contact_data {N : Network} (v : Valid N) (s : SimpleSuppression N) {x y : ℕ}
    (h : (x,y) ∈ N.contacts) : UAdj N y x ∧ ¬ BackboneAdj N x y := by
  obtain ⟨vx,vy,ne⟩ := vcon v h
  obtain ⟨_,_,rx,ry,g,g'⟩ := v.2.2.2.1 (x,y) h
  refine ⟨⟨mem_erase.mpr ⟨ry,vy⟩,mem_erase.mpr ⟨rx,vx⟩,ne.symm,
    .inl (.inr (mem_union_right _ h))⟩,?_⟩
  intro e
  exact s (x,y) h ((e.2.2.2.resolve_left g).resolve_left g')

end Replacement

open Replacement in
theorem replace_contact (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (a x y : ℕ) (hx : x ∈ Blob N a) (h : ContactAdj N x y) :
    y ∈ Blob N a ∧ Relation.ReflTransGen (Within (Blob N a) (BackboneAdj N)) x y := by
  classical
  have data : UAdj N y x ∧ ¬ BackboneAdj N x y := by
    rcases h with e|e
    · exact contact_data v s e
    · obtain ⟨⟨vx,vy,ne,_⟩,no⟩ := contact_data v s e
      exact ⟨⟨vy,vx,ne.symm,.inl (.inl (mem_union_right _ e))⟩,fun h => no (backbone_symm h)⟩
  obtain ⟨opposite,no⟩ := data
  obtain ⟨l,hd,nd,p⟩ := simple_path (backbone_path N v x y opposite.2.1 opposite.1)
  cases l with
  | nil => exact (opposite.2.2.1 (Option.some.inj hd)).elim
  | cons u t =>
    have eq : u = x := Option.some.inj hd
    subst u
    have cy : Cycle N ((x :: t) ++ [y]) := by
      refine ⟨x,t ++ [y],rfl,?_,nd,?_⟩
      · cases t with
        | nil => exact (no (List.isChain_cons_cons.mp p).1).elim
        | cons => simp
      · rw [List.append_assoc]
        exact List.isChain_split.mpr ⟨p.imp fun {_ _} e => backbone_uadj e,
          List.isChain_cons_cons.mpr ⟨opposite,List.isChain_singleton _⟩⟩
    have both := prefix_chain (x := x) (t ++ [y]) [] (by simpa using cy) p
    refine both.cons_induction (fun u => u ∈ Blob N a ∧
      ReflTransGen (Within (Blob N a) (BackboneAdj N)) x u) _ ?_ ⟨hx,.refl⟩ y (by simp)
    intro b c e hb
    have hc : c ∈ Blob N a :=
      mem_filter.mpr ⟨e.1.2.1,(mem_filter.mp hb.1).2.tail e.2⟩
    exact ⟨hc,hb.2.tail ⟨hb.1,hc,e.1⟩⟩

end LevelTwoWern
