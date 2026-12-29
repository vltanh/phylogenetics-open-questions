module
public import CherryDeficit.Climb
@[expose] public noncomputable section
namespace CherryDeficit
open List

structure Plan (X : Finset ℕ) (F : Finset Edge) where
  o : List ℕ
  r : ℕ
  s : ℕ
  ns : r ≠ s
  nod : o.Nodup
  tax : o.toFinset = X
  hd : o.head? = some r
  ms : s ∈ o
  don : ℕ → Finset ℕ
  before : ∀ v ∈ X, ∀ u ∈ don v, u ∈ X ∧ o.idxOf u < o.idxOf v
  has : ∀ v ∈ X, ∀ u ∈ X, edge v u ∈ F → o.idxOf u < o.idxOf v → u ∈ don v
  size : ∀ v ∈ X, (don v).card = if v = r then 0 else if v = s then 1 else 2

variable {X : Finset ℕ} {F : Finset Edge}

theorem plan_exists (hn : 2 ≤ X.card) (h : Degenerate X F) : Nonempty (Plan X F) := by
  obtain ⟨o,n,t,a⟩ := h
  have len : 2 ≤ o.length := by rw [←t,toFinset_card_of_nodup n] at hn;exact hn
  let r := o[0]'(by omega)
  let s := o[1]'(by omega)
  have mr : r ∈ o := getElem_mem ..
  have ms : s ∈ o := getElem_mem ..
  have i : o.idxOf r = 0 := n.idxOf_getElem _ _
  have j : o.idxOf s = 1 := n.idxOf_getElem _ _
  have ne : r ≠ s := by intro e;rw [e] at i;omega
  have hd : o.head? = some r := by rw [head?_eq_getElem?];exact getElem?_eq_getElem _
  let A := fun v => X.filter fun y => edge v y ∈ F ∧ o.idxOf y < o.idxOf v
  let B := fun v => X.filter fun y => o.idxOf y < o.idxOf v
  have sub (v) : A v ⊆ B v := by
    intro u m
    obtain ⟨p,_,q⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨p,q⟩
  have one (v) : ∃ d : Finset ℕ, v ∈ X → A v ⊆ d ∧ d ⊆ B v ∧
      d.card = if v = r then 0 else if v = s then 1 else 2 := by
    by_cases vr : v = r
    · subst v
      refine ⟨∅,fun _ => ⟨?_,Finset.empty_subset _,by simp⟩⟩
      intro u m
      have := (Finset.mem_filter.mp (sub r m)).2
      omega
    have lt := first_rank hd vr
    have rb : r ∈ B v := Finset.mem_filter.mpr ⟨by rw [←t,mem_toFinset];exact mr,lt⟩
    by_cases vs : v = s
    · subst v
      refine ⟨{r},fun _ => ⟨?_,Finset.singleton_subset_iff.mpr rb,by simp [vr]⟩⟩
      intro u m
      have := (Finset.mem_filter.mp (sub s m)).2
      exact Finset.mem_singleton.mpr ((idxOf_inj mr).mp (by omega)).symm
    have ns := mt (idxOf_inj ms).mp (Ne.symm vs)
    have sb : s ∈ B v := Finset.mem_filter.mpr ⟨by rw [←t,mem_toFinset];exact ms,by omega⟩
    by_cases m : v ∈ X
    · have two := Finset.card_le_card (Finset.insert_subset rb (Finset.singleton_subset_iff.mpr sb))
      rw [Finset.card_pair ne] at two
      obtain ⟨d,p,q,b⟩ := Finset.exists_subsuperset_card_eq (sub v) (a v m) two
      exact ⟨d,fun _ => ⟨p,q,by simp [vr,vs,b]⟩⟩
    exact ⟨∅,fun mv => (m mv).elim⟩
  choose d gd using one
  exact ⟨⟨o,r,s,ne,n,t,hd,ms,d,
    fun v m _ k => Finset.mem_filter.mp ((gd v m).2.1 k),
    fun v m _ p q b => (gd v m).1 (Finset.mem_filter.mpr ⟨p,q,b⟩),
    fun v m => (gd v m).2.2⟩⟩

namespace Plan

variable (p : Plan X F)

def cap (u : ℕ) := if u = p.r then [p.s] else []
def ordinary (u : ℕ) := p.o.reverse.filter fun v => decide (u ∈ p.don v)
def diagram : Diagram := ⟨p.o,fun u => p.cap u ++ p.ordinary u⟩

theorem mem {v} : v ∈ p.o ↔ v ∈ X := by rw [←mem_toFinset,p.tax]
theorem mr : p.r ∈ p.o := mem_of_mem_head? p.hd

theorem valid : Valid X p.diagram := by
  refine ⟨p.nod,p.tax,?_,?_⟩
  · intro u _ v m
    rcases mem_append.mp m with e|e
    · by_cases t : u = p.r
      · have : v = p.s := by simpa [cap,t] using e
        subst u v
        exact ⟨p.mem.mp p.ms,first_rank p.hd p.ns.symm⟩
      simp [cap,t] at e
    have b := mem_reverse.mp (mem_filter.mp e).1
    exact ⟨p.mem.mp b,(p.before v (p.mem.mp b) u (of_decide_eq_true (mem_filter.mp e).2)).2⟩
  intro v m
  have cp : (∑ u ∈ X, (p.cap u).count v) = if v = p.s then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem p.r (p.mem.mp p.mr) (fun u _ e => by simp [cap,e])]
    by_cases t : v = p.s <;> simp [cap,t,eq_comm]
  have cnt (u) : (p.ordinary u).count v = if u ∈ p.don v then 1 else 0 := by
    by_cases c : u ∈ p.don v
    · rw [ite_eq_left c]
      exact count_eq_one_of_mem ((nodup_reverse.mpr p.nod).filter _)
        (mem_filter.mpr ⟨mem_reverse.mpr (p.mem.mpr m),decide_eq_true c⟩)
    rw [ite_eq_right c,count_eq_zero];simp [ordinary,c]
  have fl : (X.filter fun u => u ∈ p.don v) = p.don v := by
    ext u
    exact Finset.mem_filter.trans ⟨And.right,fun b => ⟨(p.before v m _ b).1,b⟩⟩
  simp only [diagram,count_append,Finset.sum_add_distrib,cp,cnt,←Finset.sum_filter,
    Finset.sum_const,fl,smul_eq_mul,mul_one,p.size v m,p.hd]
  by_cases a : v = p.r
  · simp [a,p.ns]
  by_cases b : v = p.s <;> simp [b,a,Ne.symm a,p.ns,p.ns.symm]

end Plan
end CherryDeficit
