module
public import StackOrientation.Basic
@[expose] public noncomputable section
namespace StackOrientation
open List

def dom (l : State) := (order l).toFinset

variable {s t m : State} {B D : Finset ℕ} {x : ℕ × Finset ℕ}

theorem dom_cons : dom (x::s) = insert x.1 (dom s) := by simp [dom,order]

theorem dom_mem {v} : v ∈ dom s ↔ v ∈ order s := by simp [dom]

theorem clean : (order (x::s)).Nodup ↔ x.1 ∉ dom s ∧ (order s).Nodup := by
  simp [order,dom]

theorem restriction (s : State) (B D : Finset ℕ) :
    restrict (restrict s B) D = restrict s (B ∩ D) := by
  simp [restrict,filter_filter,Bool.and_comm]

theorem restrict_on (h : B ∩ dom s = D ∩ dom s) :
    restrict s B = restrict s D := by
  apply filter_congr
  intro a ha
  have t : a.1 ∈ dom s := dom_mem.mpr (mem_map.mpr ⟨a,ha,rfl⟩)
  have eq := Finset.ext_iff.mp h a.1
  simpa [t] using eq

theorem restrict_ins (hx : x.1 ∉ dom s) :
    restrict s (insert x.1 B) = restrict s B := by
  apply restrict_on
  ext v
  simp only [Finset.mem_inter,Finset.mem_insert]
  grind

theorem restrict_sub (h : s <+ m) (n : (order m).Nodup) : restrict m (dom s) = s := by
  induction h with
  | slnil => rfl
  | @cons l l' a sub ih =>
    obtain ⟨no,ok⟩ := clean.mp n
    have ne : a.1 ∉ dom l := fun h => no (dom_mem.mpr ((sub.map _).mem (dom_mem.mp h)))
    simpa [restrict,ne] using ih ok
  | @cons_cons l l' a _ ih =>
    obtain ⟨no,ok⟩ := clean.mp n
    rw [dom_cons]
    have aux : restrict l' (insert a.1 (dom l)) = l :=
      (restrict_ins no).trans (ih ok)
    simp [restrict] at aux ⊢
    exact aux

def Mix (s t : State) :=
  ∃ m, (order m).Nodup ∧ dom m = dom s ∪ dom t ∧ s <+ m ∧ t <+ m

theorem Mix.flip (h : Mix s t) : Mix t s := by
  obtain ⟨m,hn,e,a,b⟩ := h
  exact ⟨m,hn,e.trans (Finset.union_comm ..),b,a⟩

theorem private_step (n : (order (x::s)).Nodup) (hx : x.1 ∉ dom t)
    (eq : restrict (x::s) (dom t) = restrict t (dom (x::s)))
    (ih : restrict s (dom t) = restrict t (dom s) → Mix s t) : Mix (x::s) t := by
  rw [dom_cons,restrict_ins hx] at eq
  have a : restrict (x::s) (dom t) = restrict s (dom t) := by simp [restrict,hx]
  obtain ⟨m,mn,me,ml,mr⟩ := ih (a.symm.trans eq)
  exact ⟨x::m,clean.mpr ⟨by simp [me,hx,(clean.mp n).1],mn⟩,by simp [dom_cons,me],
    ml.cons_cons _,mr.cons _⟩

theorem blend (ns : (order s).Nodup) (nt : (order t).Nodup)
    (eq : restrict s (dom t) = restrict t (dom s)) : Mix s t := by
  induction s generalizing t with
  | nil => exact ⟨t,nt,by simp [dom,order],nil_sublist _,Sublist.refl _⟩
  | cons x s left =>
    induction t with
    | nil => exact ⟨_,ns,by simp [dom,order],Sublist.refl _,nil_sublist _⟩
    | cons y t right =>
      by_cases a : x.1 ∈ dom (y::t)
      case neg => exact private_step ns a eq (left (clean.mp ns).2 nt)
      by_cases b : y.1 ∈ dom (x::s)
      case neg => exact (private_step nt b eq.symm (fun e => (right (clean.mp nt).2 e.symm).flip)).flip
      have hr : x = y ∧ restrict s (dom (y::t)) = restrict t (dom (x::s)) := by
        simpa [restrict,a,b] using eq
      obtain ⟨rfl,q⟩ := hr
      obtain ⟨xs,sn⟩ := clean.mp ns
      obtain ⟨xt,tn⟩ := clean.mp nt
      rw [dom_cons,dom_cons,restrict_ins xs,restrict_ins xt] at q
      obtain ⟨m,mn,me,ml,mr⟩ := left sn tn q
      exact ⟨x::m,clean.mpr ⟨by simp [me,xs,xt],mn⟩,by simp [dom_cons,me],
        ml.cons_cons _,mr.cons_cons _⟩

theorem restrict_dom (s : State) (B : Finset ℕ) : dom (restrict s B) = dom s ∩ B := by
  ext v
  simp [dom,order,restrict]

theorem whole (s : State) (b : dom s ⊆ B) : restrict s B = s := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact decide_eq_true (b (dom_mem.mpr (mem_map.mpr ⟨a,ha,rfl⟩)))

theorem global_state {T : Decomp} {H : Graph} {r : ℕ} {S : ℕ → State}
    (ht : Valid H T) (c : Compatible H r T S) :
    ∃ m, (order m).Nodup ∧ dom m = H.vertices ∧ ∀ i < T.count, restrict m (T.bag i) = S i := by
  obtain ⟨n,p,b,v,_,run⟩ := ht
  have g (k) (bound : k ≤ T.count) : ∃ m, (order m).Nodup ∧
      (∀ u, u ∈ dom m ↔ ∃ j < k, u ∈ T.bag j) ∧ ∀ i < k, S i <+ m := by
    induction k with
    | zero => exact ⟨[],by simp [order],by simp [dom,order],by simp⟩
    | succ i ih =>
      obtain ⟨m,mn,d,sub⟩ := ih (by omega)
      have inside : i < T.count := bound
      obtain ⟨sn,se,_⟩ := c.1 _ inside
      change dom (S i) = T.bag i at se
      have eq : restrict (S i) (dom m) = restrict m (dom (S i)) := by
        rw [se]
        by_cases z : i = 0
        · subst i
          have nil : m = [] := by
            cases m with
            | nil => rfl
            | cons x l => have := d x.1; simp [dom_cons] at this
          simp [nil,restrict,dom,order]
        have pos : 0 < i := Nat.pos_iff_ne_zero.mpr z
        have lt := p i inside pos
        have join : T.bag i ∩ dom m = T.bag i ∩ T.bag (T.parent i) := by
          ext u
          simp only [Finset.mem_inter,d]
          constructor
          · rintro ⟨ui,j,hj,uj⟩
            exact ⟨ui,run _ inside _ hj (Finset.mem_inter.mpr ⟨ui,uj⟩)⟩
          exact fun h => ⟨h.1,_,lt,h.2⟩
        have shared := c.2 i inside pos
        have rt : restrict m (T.bag (T.parent i)) = S (T.parent i) := by
          rw [←show dom (S (T.parent i)) = _ from (c.1 _ (lt.trans inside)).2.1]
          exact restrict_sub (sub _ lt) mn
        calc
          _ = restrict (restrict (S i) (T.bag i)) (dom m) := by rw [whole _ se.subset]
          _ = restrict (S (T.parent i)) (T.bag i ∩ T.bag (T.parent i)) := by
            rw [restriction,join]; exact shared
          _ = _ := by
            rw [←rt,restriction]
            apply restrict_on
            ext u
            have := Finset.ext_iff.mp join u
            simp only [Finset.mem_inter] at *
            tauto
      obtain ⟨w,wn,we,l,q⟩ := blend sn mn eq
      refine ⟨w,wn,?_,?_⟩
      · intro u
        rw [we,se,Finset.mem_union,d]
        constructor
        · rintro (h|⟨j,hj,h⟩)
          · exact ⟨i,by omega,h⟩
          exact ⟨j,by omega,h⟩
        rintro ⟨j,hj,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with v|rfl
        · exact .inr ⟨j,v,h⟩
        exact .inl h
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with v|rfl
      · exact (sub _ v).trans q
      exact l
  obtain ⟨m,mn,d,sub⟩ := g _ le_rfl
  refine ⟨m,mn,?_,?_⟩
  · ext u
    rw [d]
    exact ⟨by rintro ⟨j,hj,h⟩; exact b _ hj h,v u⟩
  intro i hi
  rw [←show dom (S i) = _ from (c.1 _ hi).2.1]
  exact restrict_sub (sub _ hi) mn

theorem pred_restrict {v} (hv : v ∈ B) : predSet (restrict s B) v = predSet s v := by
  unfold predSet restrict
  rw [filter_filter]
  congr 2
  apply filter_congr
  intro x _
  by_cases e : x.1 = v
  · simp [e,hv]
  simp [e]

theorem pred_lookup (n : (order s).Nodup) (m : x ∈ s) : predSet s x.1 = x.2 := by
  induction s with
  | nil => simp at m
  | cons a t ih =>
    obtain ⟨ne,tn⟩ := clean.mp n
    rcases mem_cons.mp m with rfl|m
    · have nil : t.filter (fun b => b.1 == x.1) = [] := by
        apply filter_eq_nil_iff.mpr
        intro y hy
        simp only [beq_iff_eq]
        exact fun e => ne (dom_mem.mpr (mem_map.mpr ⟨y,hy,e⟩))
      simp [predSet,nil]
    have neq : a.1 ≠ x.1 := fun e => ne (dom_mem.mpr (mem_map.mpr ⟨x,m,e.symm⟩))
    simpa [predSet,neq] using ih tn m

theorem idx_distinct {u v} {l : List ℕ} (a : u ∈ l) (b : v ∈ l) (ne : u ≠ v) :
    l.idxOf u ≠ l.idxOf v := by
  induction l with
  | nil => simp at a
  | cons x t ih =>
    by_cases e : u = x
    · subst x; simp [ne]
    by_cases f : v = x
    · subst x; simp [Ne.symm ne]
    simp only [mem_cons,e,f,false_or] at a b
    simp [Ne.symm e,Ne.symm f,ih a b]

theorem idx_filter {l : List ℕ} (n : l.Nodup) {u v} (a : u ∈ B) (b : v ∈ B)
    (p : u ∈ l) (q : v ∈ l) :
    let t := l.filter fun x => x ∈ B
    t.idxOf u < t.idxOf v ↔ l.idxOf u < l.idxOf v := by
  induction l with
  | nil => simp at p
  | cons x t ih =>
    by_cases e : u = x
    · subst x
      by_cases h : v = u
      · subst v; simp
      simp [a,Ne.symm h]
    by_cases f : v = x
    · subst x; simp [b,Ne.symm e]
    simp only [mem_cons,e,f,false_or] at p q
    have g := ih n.tail p q
    by_cases h : x ∈ B <;> simp [Ne.symm e,Ne.symm f,h] at g ⊢ <;> exact g

theorem idx_restrict (n : (order s).Nodup) (sub : B ⊆ dom s) {u v} (a : u ∈ B) (b : v ∈ B) :
    (order (restrict s B)).idxOf u < (order (restrict s B)).idxOf v ↔
      (order s).idxOf u < (order s).idxOf v := by
  have step := idx_filter n a b (dom_mem.mp (sub a)) (dom_mem.mp (sub b))
  simp only [order,filter_map] at step
  exact step

end StackOrientation
