module

public import CoopVerify.HubDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {S A B : Set Chord} {x y p q : Chord} {k : ℕ}

lemma paint_cover : Paint S k ↔ Covers S k := by
  constructor
  · rintro ⟨color,t⟩
    refine ⟨fun i => {x | ∃ e, color e = i ∧ Event.uses e x},fun i => ⟨?_,?_⟩,
      fun e => ⟨color e,⟨e,rfl,.inl rfl⟩,⟨e,rfl,.inr rfl⟩⟩⟩
    · rintro x ⟨e,_,rfl|rfl⟩
      · exact e.src
      exact e.dst
    rintro x ⟨e,h,l⟩ y ⟨g,u,v⟩
    exact by_contra (fun bad => t e g ⟨_,_,l,v,bad⟩ (h.trans u.symm))
  rintro ⟨D,h,t⟩
  choose color c using t
  refine ⟨color,?_⟩
  rintro e g ⟨x,y,u,v,bad⟩ eq
  have sx : x ∈ D (color e) := by
    rcases u with rfl|rfl
    · exact (c e).1
    exact (c e).2
  rw [eq] at sx
  have sy : y ∈ D (color g) := by
    rcases v with rfl|rfl
    · exact (c g).1
    exact (c g).2
  exact bad ((h _).2 x sx y sy)

lemma distinct_pair (h : Gates A B) (p : x ∈ A \ B) :
    ∃ y ∈ B \ A, ¬ Meet x y := by
  by_contra! z
  apply p.2
  apply h.maximalRight _ p.1
  intro y t
  by_cases ya : y ∈ A
  · exact h.left _ ya _ p.1
  exact (z y ⟨t,ya⟩).symm

lemma corridor_order (h : Gates A B) (xA : x ∈ A \ B) (yB : y ∈ B \ A)
    (order : x.hi < y.lo) (pA : p ∈ A \ B) (qB : q ∈ B \ A)
    {r l : ℕ} (hr : r = p.lo ∨ r = p.hi) (hl : l = q.lo ∨ l = q.hi)
    (pr : x.hi ≤ r ∧ r ≤ y.lo) (ql : x.hi ≤ l ∧ l ≤ y.lo) : r ≤ l := by
  by_contra! bad
  have pp := h.left _ xA.1 _ pA.1
  have qq := h.right _ yB.1 _ qB.1
  have away := h.separate _ pA _ qB
  have xp := x.ordered
  have yp := y.ordered
  have pd := p.ordered
  have qd := q.ordered
  unfold Meet at pp qq
  unfold Interlace at away
  have eqp : r = p.hi := by omega
  have eqq : l = q.lo := by omega
  have joint : p.lo = x.hi ∧ q.lo = x.hi ∨ p.hi = y.lo ∧ q.hi = y.lo := by omega
  rcases joint with joint|joint
  · apply qB.2
    apply h.maximalLeft _ qB.1
    intro z az
    have zx := h.left _ az _ xA.1
    have zp := h.left _ az _ pA.1
    have zd := z.ordered
    unfold Meet at *
    omega
  apply pA.2
  apply h.maximalRight _ pA.1
  intro z bz
  have zy := h.right _ bz _ yB.1
  have zq := h.right _ bz _ qB.1
  have zd := z.ordered
  unfold Meet at *
  omega

lemma saturate (h : S.Finite) (a : A ⊆ S) (b : IncidentClique A) :
    ∃ T, A ⊆ T ∧ T ⊆ S ∧ IncidentClique T ∧
      ∀ x ∈ S, (∀ y ∈ T, Meet y x) → x ∈ T := by
  let F := {Q | A ⊆ Q ∧ Q ⊆ S ∧ IncidentClique Q}
  have finite : F.Finite := h.powerset.subset (fun _ g => g.2.1)
  obtain ⟨T,⟨p,q,r⟩,maximal⟩ := finite.exists_maximal ⟨A,Set.Subset.rfl,a,b⟩
  refine ⟨T,p,q,r,?_⟩
  intro x u t
  have ok : insert x T ∈ F := by
    refine ⟨p.trans (Set.subset_insert _ _),Set.insert_subset u q,?_⟩
    rintro i (rfl|i) j (rfl|j)
    · exact Or.inl ⟨le_rfl,Chord.ordered _ |>.le,le_rfl⟩
    · exact (t _ j).symm
    · exact t _ i
    exact r _ i _ j
  exact maximal ok (Set.subset_insert _ _) (Set.mem_insert _ _)

lemma saturate_two (h : S.Finite) (color : Paint S 2) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ Gates A B ∧
      ∀ x ∈ S, ∀ y ∈ S, Interlace x y → x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B := by
  obtain ⟨D,m,t⟩ := paint_cover.mp color
  obtain ⟨A,p,q,r,l⟩ := saturate h (m 0).1 (m 0).2
  obtain ⟨B,u,v,w,j⟩ := saturate h (m 1).1 (m 1).2
  have full : ∀ x ∈ S, ∀ y ∈ S, Interlace x y → x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B := by
    intro x xs y ys z
    obtain ⟨i,a,b⟩ := t ⟨(x,y),xs,ys,z⟩
    fin_cases i
    · exact Or.inl ⟨p a,p b⟩
    exact Or.inr ⟨u a,u b⟩
  refine ⟨A,B,q,v,⟨r,w,fun y b => l y (v b),fun x a => j x (q a),?_⟩,full⟩
  intro x a y b z
  rcases full _ (q a.1) _ (v b.1) z with k|k
  · exact b.2 k.2
  exact a.2 k.1

lemma corridor_cut (h : Gates A B) (xA : x ∈ A \ B) (yB : y ∈ B \ A)
    (order : x.hi < y.lo) :
    ∃ cut : ℕ, x.hi ≤ cut ∧ cut ≤ y.lo ∧
      (∀ p ∈ A \ B, ∀ r, (r = p.lo ∨ r = p.hi) → r ≤ y.lo → r ≤ cut) ∧
      (∀ q ∈ B \ A, ∀ l, (l = q.lo ∨ l = q.hi) → x.hi ≤ l → cut ≤ l) := by
  let D := (Icc x.hi y.lo).filter (fun r => ∃ p ∈ A \ B, r = p.lo ∨ r = p.hi)
  have start : x.hi ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,order.le⟩,x,xA,.inr rfl⟩
  have ne : D.Nonempty := ⟨_,start⟩
  obtain ⟨m,p,u,t⟩ := mem_filter.mp (max'_mem D ne)
  obtain ⟨c,d⟩ := mem_Icc.mp m
  refine ⟨_,c,d,?_,?_⟩
  · intro z a r e b
    by_cases k : x.hi ≤ r
    · exact le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨k,b⟩,z,a,e⟩)
    exact le_trans (le_of_not_ge k) c
  intro q b l eq e
  by_cases k : l ≤ y.lo
  · exact corridor_order h xA yB order u b t eq ⟨c,d⟩ ⟨e,k⟩
  exact le_trans d (le_of_not_ge k)

variable {V E : Type} {H : Supply V E}

lemma stationary {c : V → Bool} {a b z : V} {r : List E}
    (t : Journey H a r b) (l : H.changes c r = 0) (p : UsesVertex H r z) : c z = c a := by
  induction t with
  | stay => simp [UsesVertex] at p
  | @move x y v e w m _ ih =>
    change H.step c e + H.changes c w = 0 at l
    obtain ⟨u,k⟩ := Nat.add_eq_zero_iff.mp l
    have same : c y = c x := by
      rcases m with j|j
      · simpa [Supply.step,j,delta,eq_comm] using u
      simpa [Supply.step,j,delta] using u
    obtain ⟨i,h,d⟩ := p
    rcases List.mem_cons.mp h with rfl|r
    · rcases m with j|j <;> simp [j] at d <;> rcases d with rfl|rfl <;> simp [same]
    exact (ih k ⟨_,r,d⟩).trans same

lemma outside (h : ¬ Meet p q) :
    (chordBit p q.lo = false ∧ chordBit p q.hi = false) ∨
    (chordBit q p.lo = false ∧ chordBit q p.hi = false) := by
  have := p.ordered
  have := q.ordered
  unfold Meet at h
  simp only [chordBit,decide_eq_false_iff_not]
  omega

lemma cannot_share (A : DiskRoutes H S k) (i : Fin k) (p q : Chord)
    (m : p ∈ S) (u : q ∈ S) (l : UsesVertex H (A.route p) (A.center i))
    (r : UsesVertex H (A.route q) (A.center i))
    (out : chordBit p q.lo = false ∧ chordBit p q.hi = false) : False := by
  obtain ⟨c,test⟩ := A.cuts _ m
  obtain ⟨a,b,g⟩ := test p m
  obtain ⟨d,e,j⟩ := test q u
  rw [a,b] at g
  rw [d,e,out.1,out.2] at j
  have wp := stationary (A.paths p m) (c := c)
    (g.trans (by simp [chordBit,p.ordered.le,delta])) l
  have wq := stationary (A.paths q u) (c := c) (j.trans (by simp [delta])) r
  rw [wp,a,d,out.1] at wq
  simp [chordBit,p.ordered.le] at wq

lemma paint_of_routes (A : DiskRoutes H S k) : Paint S k := by
  apply paint_cover.mpr
  refine ⟨fun i => {p | p ∈ S ∧ UsesVertex H (A.route p) (A.center i)},?_,?_⟩
  · refine fun i => ⟨fun _ h => h.1,?_⟩
    rintro p ⟨m,l⟩ q ⟨u,r⟩
    by_contra h
    rcases outside h with z|z
    · exact cannot_share A i p q m u l r z
    exact cannot_share A i q p u m r l z
  intro e
  obtain ⟨i,u,v⟩ := A.crossing _ e.src _ e.dst e.hit
  exact ⟨i,⟨e.src,u⟩,⟨e.dst,v⟩⟩

end
end CoopVerify
