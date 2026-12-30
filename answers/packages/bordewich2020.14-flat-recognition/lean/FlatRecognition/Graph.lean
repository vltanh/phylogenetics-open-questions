module
public import FlatRecognition.Orders
@[expose] public noncomputable section
namespace FlatRecognition
open List
open scoped Classical
variable {ι α : Type} {M : Matrix ι α} {w : List α} {i j : ι}

def Apart (w : List α) (u v : α → Bool) :=
  ∃ l r : List α, w = l++r ∧ (∀ x, u x = true → x ∈ l) ∧ (∀ x, v x = true → x ∈ r)

theorem apart_iff {u v : α → Bool} (hw : isOrder w) :
    Apart w u v ↔ ∀ x y, u x = true → v y = true → [x,y] <+ w := by
  constructor
  · rintro ⟨l,r,rfl,a,b⟩ x y hx hy
    exact (singleton_sublist.mpr (a x hx)).append (singleton_sublist.mpr (b y hy))
  intro h
  suffices ∀ p : List α, p.Nodup → (∀ x ∈ p, ∀ y ∈ p, u x = true → v y = true → [x,y] <+ p) →
      ∃ l r, p = l ++ r ∧ (∀ x ∈ p, u x = true → x ∈ l) ∧ (∀ y ∈ p, v y = true → y ∈ r) by
    obtain ⟨l,r,e,a,b⟩ := this w hw.1 (fun x _ y _ => h x y)
    exact ⟨l,r,e,fun x => a x (hw.2 x),fun y => b y (hw.2 y)⟩
  intro p
  induction p with
  | nil => exact fun _ _ => ⟨[],[],by simp⟩
  | cons a p ih =>
    intro nd sep
    by_cases t : v a = true
    · refine ⟨[],a::p,rfl,?_,fun _ y _ => y⟩
      intro x hx ux
      have k := sep x hx a (by simp) ux t
      have g := differ nd k
      have s := ((mem_cons.mp hx).resolve_left g)
      exact (oneWay nd k ((singleton_sublist.mpr s).cons_cons a)).elim
    have f : ∀ x ∈ p, ∀ y ∈ p, u x = true → v y = true → [x,y] <+ p := by
      intro x hx y hy ux vy
      have g := sep x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy) ux vy
      rcases sublist_cons_iff.mp g with e|⟨s,e,_⟩
      · exact e
      exact (nd.notMem ((cons.inj e).1 ▸ hx)).elim
    obtain ⟨l,r,e,b,c⟩ := ih nd.tail f
    refine ⟨a::l,r,by simp [e],?_,?_⟩
    · intro x hx ux
      exact mem_cons.mpr ((mem_cons.mp hx).imp_right (fun h => b x h ux))
    intro x hx vx
    rcases mem_cons.mp hx with rfl|hx
    · exact (t vx).elim
    exact c x hx vx

theorem split_apart : separated M ↔ ∃ w, isOrder w ∧
    ∀ i j, (¬∃ x, M i x = true ∧ M j x = true) →
      Apart w (M i) (M j) ∨ Apart w (M j) (M i) := by
  unfold separated Apart
  constructor
  · rintro ⟨p,hp,k⟩
    refine ⟨p,hp,fun i j d => ?_⟩
    obtain ⟨l,r,e,h|h⟩ := k i j d
    · exact Or.inl ⟨l,r,e,h⟩
    exact Or.inr ⟨l,r,e,h⟩
  rintro ⟨p,hp,k⟩
  refine ⟨p,hp,fun i j d => ?_⟩
  rcases k i j d with ⟨l,r,e,h⟩|⟨l,r,e,h⟩
  · exact ⟨l,r,e,Or.inl h⟩
  exact ⟨l,r,e,Or.inr h⟩

theorem apart_front {u v : α → Bool} (hw : isOrder w) (h : Apart w u v) : Front w u v :=
  front_iff.mpr fun _ _ t a b => oneWay hw.1 t ((apart_iff hw).mp h _ _ b.1 a.1)

theorem front_apart {u v : α → Bool} (hw : isOrder w) (h : Front w u v)
    (d : ¬ ∃ x, u x = true ∧ v x = true) : Apart w u v := by
  apply (apart_iff hw).mpr
  intro x y a b
  have n : v x = false := Bool.eq_false_iff.mpr (fun e => d ⟨x,a,e⟩)
  have m : u y = false := Bool.eq_false_iff.mpr (fun e => d ⟨y,e,b⟩)
  exact (both (hw.2 x) (hw.2 y) (by rintro rfl; simp_all)).resolve_right
    (fun g => front_iff.mp h g ⟨b,m⟩ ⟨a,n⟩)

theorem two_points [Fintype α] (two : onlyPairs M) (i : ι) :
    ∃ x y, x ≠ y ∧ ∀ z, M i z = true ↔ z = x ∨ z = y := by
  obtain ⟨x,y,e,h⟩ := Finset.card_eq_two.mp (two i)
  exact ⟨x,y,e,fun z => by simpa using (Finset.ext_iff.mp h z)⟩

theorem shared_one [Fintype α] (two : onlyPairs M)
    {x y z : α} (hx : M i x = true) (hy : M i y = true) (hz : M i z = true)
    (e : x ≠ z) : y = x ∨ y = z := by
  obtain ⟨a,b,_,h⟩ := two_points two i
  rw [h] at hx hy hz
  grind

theorem graph_separation [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (_simple : simpleRows M) :
    unsignedFree M ↔ separated M := by
  rw [split_apart]
  constructor
  · rintro ⟨w,hw,g⟩
    refine ⟨w,hw,fun i j d => ?_⟩
    rcases split_front (g i j) with h|h
    · exact .inl (front_apart hw h d)
    exact .inr (front_apart hw h (by simpa [and_comm] using d))
  rintro ⟨w,hw,g⟩
  refine ⟨w,hw,?_⟩
  intro i j
  by_cases h : ∃ t, M i t = true ∧ M j t = true
  · obtain ⟨t,a,b⟩ := h
    rintro ⟨x,y,z,s,dx,_,dz,e,_⟩
    have ne : x ≠ z := differ hw.1 (((sublist_cons_self y [z]).cons_cons x).trans s)
    cases k : M i x
    · have hx := Bool.eq_true_of_not_eq_false (fun f => dx (k.trans f.symm))
      have hz := Bool.eq_true_of_not_eq_false (fun f => dz (e.symm.trans (k.trans f.symm)))
      rcases shared_one two hx b hz ne with rfl|rfl <;> simp_all
    · rcases shared_one two k a (e.symm.trans k) ne with rfl|rfl <;> simp_all
  rcases g i j h with d|d
  · exact front_ok (apart_front hw d)
  exact ok_sym (front_ok (apart_front hw d))

theorem from_positions [Fintype α] (f : α → ℝ)
    (h : ∀ i j, (¬∃ x, M i x = true ∧ M j x = true) →
       (∀ x y, M i x = true → M j y = true → f x < f y) ∨
       (∀ x y, M j x = true → M i y = true → f x < f y)) : separated M := by
  obtain ⟨p,hp⟩ := enumOrder (α:=α)
  let le := fun x y => decide (f x ≤ f y)
  let q := p.mergeSort le
  have hq : isOrder q := perOrder hp (mergeSort_perm p le)
  have line : q.Pairwise (fun x y => f x ≤ f y) := by
    have t : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ a b => a.trans b
    have u : ∀ a b, (le a b || le b a) = true := by simpa [le] using fun a b => le_total (f a) (f b)
    simpa [q,le] using pairwise_mergeSort t u p
  have ok (x y) (e : f x < f y) : [x,y] <+ q := by
    rcases both (hq.2 x) (hq.2 y) (by rintro rfl; simp at e) with g|g
    · exact g
    exact (e.not_ge (pairwise_iff_forall_sublist.mp line g)).elim
  apply split_apart.mpr
  refine ⟨q,hq,fun i j d => ?_⟩
  rw [apart_iff hq,apart_iff hq]
  exact (h i j d).imp (fun a x y u v => ok _ _ (a x y u v)) (fun a x y u v => ok _ _ (a x y u v))

theorem interval_separated [Fintype ι] [Fintype α] (h : intervalLineGraph M) : separated M := by
  obtain ⟨l,r,_,meet⟩ := h
  have point (x) : ∃ t, ∀ i, M i x = true → l i ≤ t ∧ t ≤ r i := by
    let E := Finset.univ.filter fun i => M i x = true
    by_cases h : E.Nonempty
    · obtain ⟨i,hi,g⟩ := Finset.exists_max_image E l h
      exact ⟨l i,fun j hj => ⟨g j (by simp [E,hj]),((meet i j).mp
        ⟨x,(Finset.mem_filter.mp hi).2,hj⟩).1⟩⟩
    exact ⟨0,fun i hi => (h ⟨i,by simp [E,hi]⟩).elim⟩
  choose f hf using point
  apply from_positions f
  intro i j d
  rcases lt_or_ge (r i) (l j) with e|e
  · exact .inl (fun x y a b => ((hf x i a).2.trans_lt e).trans_le (hf y j b).1)
  have t : r j < l i := lt_of_not_ge (fun k => d ((meet i j).mpr ⟨k,e⟩))
  exact .inr (fun x y a b => ((hf x j a).2.trans_lt t).trans_le (hf y i b).1)

theorem separated_interval [Fintype α] (h : separated M)
    (nonempty : ∀ i, ∃ x, M i x = true) : intervalLineGraph M := by
  obtain ⟨w,hw,g⟩ := split_apart.mp h
  let f := fun x : α => (w.idxOf x : ℝ)
  have inc : w.Pairwise (fun x y => f x < f y) := by
    rw [pairwise_iff_getElem]
    intro a b ha hb hab
    simp [f,hw.1.idxOf_getElem,hab]
  let E := fun i => Finset.univ.filter fun x => M i x = true
  have ne (i) : (E i).Nonempty := by simpa [E,Finset.Nonempty] using nonempty i
  choose l hl gl using fun i => Finset.exists_min_image (E i) f (ne i)
  choose r hr gr using fun i => Finset.exists_max_image (E i) f (ne i)
  refine ⟨fun i => f (l i),fun i => f (r i),fun i => gl i _ (hr i),fun i j => ?_⟩
  constructor
  · rintro ⟨x,hx,hy⟩
    have a : x ∈ E i := by simp [E,hx]
    have b : x ∈ E j := by simp [E,hy]
    exact ⟨(gl i x a).trans (gr j x b),(gl j x b).trans (gr i x a)⟩
  intro v
  by_contra d
  have t (i j) (a : Apart w (M i) (M j)) : f (r i) < f (l j) :=
    pairwise_iff_forall_sublist.mp inc ((apart_iff hw).mp a _ _
      (Finset.mem_filter.mp (hr i)).2 (Finset.mem_filter.mp (hl j)).2)
  exact (g i j d).elim (fun a => (t i j a).not_ge v.2) (fun a => (t j i a).not_ge v.1)

theorem separation_interval [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (_simple : simpleRows M) :
    separated M ↔ intervalLineGraph M := by
  refine ⟨fun h => separated_interval h ?_,interval_separated⟩
  intro i
  obtain ⟨x,y,_,g⟩ := two_points two i
  exact ⟨x,(g x).mpr (.inl rfl)⟩

end FlatRecognition
