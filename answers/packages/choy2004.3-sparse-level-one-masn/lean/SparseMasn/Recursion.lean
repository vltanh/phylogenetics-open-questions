module

public import SparseMasn.Languages

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {s t : State v → State w → ℕ} {k : ℕ}

structure Bound (G : Grammar n v) (H : Grammar n w) (s : State v → State w → ℕ)
    (u : State v) (z : State w) (k : ℕ) : Prop where
  literal : ∀ {i}, G.literal u = some i → H.literal z = some i → 1 ≤ k
  left : ∀ {a}, G.Edge u a → s a z ≤ k
  right : ∀ {b}, H.Edge z b → s u b ≤ k
  fork : ∀ {a b c d}, Fork G u a b → Fork H z c d → s a c + s b d ≤ k

theorem list_max (l : List ℕ) (seed : ℕ) :
    l.foldl max seed ≤ k ↔ seed ≤ k ∧ ∀ x ∈ l, x ≤ k := by
  induction l generalizing seed with
  | nil => simp
  | cons x l ih => simp [ih,max_le_iff,and_assoc]

theorem literal_bound (a b : Option (Fin n)) :
    ((match a, b with
    | some i, some j => if i = j then 1 else 0
    | _, _ => 0) ≤ k) ↔ ∀ i, a = some i → b = some i → 1 ≤ k := by
  cases a <;> cases b <;> simp; split <;> simp_all; grind

theorem recurrence_bound :
    recurrence G H s u z ≤ k ↔ Bound G H s u z k := by
  unfold recurrence
  simp only [list_max, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l,j⟩
    refine ⟨fun {i} e f => (literal_bound (G.literal u) (H.literal z)).mp l i e f,fun {a} e => j _ (.inl (.inl ⟨_,e,rfl⟩)),
      fun {b} f => j _ (.inl (.inr ⟨_,f,rfl⟩)),?_⟩
    rintro a b c d (f|f) (e|e)
    · exact j _ (.inr ⟨_,f,_,e,.inl rfl⟩)
    · exact j _ (.inr ⟨_,f,_,e,.inr rfl⟩)
    · rw [Nat.add_comm]; exact j _ (.inr ⟨_,f,_,e,.inr rfl⟩)
    · rw [Nat.add_comm]; exact j _ (.inr ⟨_,f,_,e,.inl rfl⟩)
  · intro h
    refine ⟨(literal_bound (G.literal u) (H.literal z)).mpr (fun _ => h.literal),?_⟩
    rintro i ((⟨a,e,rfl⟩|⟨b,f,rfl⟩)|⟨⟨a,b⟩,f,⟨c,d⟩,e,rfl|rfl⟩)
    · exact h.left e
    · exact h.right f
    · exact h.fork (.inl f) (.inl e)
    · exact h.fork (.inl f) (.inr e)

theorem Bound.upper (h : Bound G H s u z k) (a : Accepts G u T) (b : Accepts H z T)
    (left : ∀ a, G.Edge u a → ∀ T, Accepts G a T → Accepts H z T → T.leafCount ≤ s a z)
    (right : ∀ b, H.Edge z b → ∀ T, Accepts G u T → Accepts H b T → T.leafCount ≤ s u b)
    (both : ∀ a b c d, Fork G u a b → Fork H z c d →
      ∀ X Y, Accepts G a X → Accepts H c X → Accepts G b Y → Accepts H d Y →
        X.leafCount + Y.leafCount ≤ s a c + s b d) :
    T.leafCount ≤ k := by
  by_cases l : ∃ a, G.Edge u a ∧ Accepts G a T
  · obtain ⟨_,e,t⟩ := l
    exact le_trans (left _ e _ t b) (h.left e)
  by_cases r : ∃ b, H.Edge z b ∧ Accepts H b T
  · obtain ⟨_,e,t⟩ := r
    exact le_trans (right _ e _ a t) (h.right e)
  rcases a.view with rfl|⟨i,rfl,t⟩|m|⟨a,b',X,Y,rfl,f,_,_,x,y⟩
  · exact Nat.zero_le _
  · rcases b.view with e|⟨j,e,p⟩|m|⟨_,_,_,_,e,_⟩
    · contradiction
    · cases e; exact h.literal t p
    · contradiction
    · contradiction
  · contradiction
  · rcases b.view with e|⟨j,e,_⟩|m|⟨c,d,Z,W,e,g,_,_,p,q⟩
    · contradiction
    · contradiction
    · contradiction
    · cases e; exact le_trans (both _ _ _ _ f g _ _ x p y q) (h.fork f g)

theorem Best.fixed (h : Best G H s) (cg : Closed G) (ch : Closed H) (u z) :
    s u z = recurrence G H s u z := by
  apply le_antisymm
  · obtain ⟨_,⟨l,r,_⟩,e⟩ := h u z
    rw [e]
    exact (recurrence_bound.mp le_rfl).upper l r
      (fun _ _ _ => h.le) (fun _ _ _ => h.le)
      (fun _ _ _ _ _ _ _ _ a b c d => Nat.add_le_add (h.le a b) (h.le c d))
  · exact recurrence_bound.mpr
      ⟨fun e f => h.le (.literal e) (.literal f),
        fun e => h.mono (.edge e) (.refl _),fun e => h.mono (.refl _) (.edge e),
        fun f k => h.join cg ch f k⟩

theorem recurrence_le (cg : Closed G)
    (l : ∀ a, G.Edge u a → ∀ b, s a b ≤ t a b)
    (r : ∀ b, H.Edge z b → s u b ≤ t u b) :
    recurrence G H s u z ≤ recurrence G H t u z := by
  have h : Bound G H t u z (recurrence G H t u z) := recurrence_bound.mp le_rfl
  exact recurrence_bound.mpr ⟨h.literal,fun e => le_trans (l _ e _) (h.left e),
    fun e => le_trans (r _ e) (h.right e),fun f k =>
      le_trans (Nat.add_le_add (l _ (cg f).1 _) (l _ (cg f).2 _)) (h.fork f k)⟩

theorem fixed_le (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N)
    (mh : H.Represents M) (fs : ∀ u z, s u z = recurrence G H s u z)
    (ft : ∀ u z, t u z = recurrence G H t u z) : ∀ u z, s u z ≤ t u z := by
  intro u
  induction u using WellFounded.induction (measure (fun u : State v => #(N.descendants u.1))).wf with
  | h u ih =>
    intro z
    induction z using WellFounded.induction (measure (fun z : State w => #(M.descendants z.1))).wf with
    | h z jh =>
      rw [fs u z,ft u z]
      exact recurrence_le ng.closed
        (fun a e => ih a (Network.down vn (ng.2.2.2.1 _ _ e)))
        (fun b e => jh b (Network.down vm (mh.2.2.2.1 _ _ e)))

theorem fixed_best (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N)
    (mh : H.Represents M) (fs : ∀ u z, s u z = recurrence G H s u z) :
    Best G H s := by
  have h := best_exists vn ng H
  have fo := h.fixed ng.closed mh.closed
  have eq : s = optimum G H := funext (fun u => funext (fun z => le_antisymm
    (fixed_le vn vm ng mh fs fo _ _) (fixed_le vn vm ng mh fo fs _ _)))
  exact eq.symm ▸ h

end SparseMasn
