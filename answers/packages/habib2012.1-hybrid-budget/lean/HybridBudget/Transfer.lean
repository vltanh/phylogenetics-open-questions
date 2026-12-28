module

public import HybridBudget.Freeze

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

lemma Closed.trace (h : Closed E z) (f : Part S E) (p : Path S u v)
    (q : Path E z v) : Path E z u ∨ Path S u z := by
  induction p with
  | refl => exact .inl q
  | @tail a b p e ih =>
    by_cases eq : b = z
    · subst b;exact .inr (.tail p e)
    exact ih (h (f e) q eq)

lemma Closed.selected [Fintype V] (h : Closed E z) (s : Sel E S) (g : Frame E ρ)
    (p : Path E z v) : Path S z v := by
  induction eq : depth E v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases vz : v = z
    · rw [vz]
    have t := p
    rcases t.cases_tail with e|⟨a,_,e⟩
    · exact (vz e).elim
    obtain ⟨w,t⟩ := s.enter e
    exact .tail (ih _ (eq ▸ depth_inc g.dag (s.sub t)) (h (s.sub t) p vz) rfl) t

lemma Closed.close [Fintype V] (h : Closed E z) (g : Frame E ρ) (s : Sel E S)
    (p : Path E z a) (q : Path E z b) (n : ¬ Path E z c) : Close S a b c :=
  ⟨z,h.selected s g p,h.selected s g q,fun x => n (path_sub s.sub x)⟩

lemma move_inside (d : Free E) (f : Part S E)
    (agree : ∀ ⦃a b⦄, Interior E z b → (S a b ↔ R a b))
    (start : Path E z u) (p : Path S u v) : Path R u v := by
  induction p with
  | refl => exact .refl
  | @tail a b q e ih =>
    have path := start.trans (path_sub f q)
    have eq : b ≠ z := fun h => dag_edge d (f e) (h.symm ▸ path)
    exact .tail ih ((agree ⟨path.tail (f e),eq⟩).mp e)

lemma Closed.transfer_inside [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (s : Sel E S) (r : Sel E R) (aIn : Path E z a) (cIn : Path E z c)
    (agree : ∀ ⦃u v⦄, Interior E z v → (S u v ↔ R u v)) (p : Close S a b c) :
    Close R a b c := by
  obtain ⟨u,i,j,k⟩ := p
  have start := (h.trace s.sub i aIn).resolve_right (fun q => k (q.trans (h.selected s g cIn)))
  exact ⟨u,move_inside g.dag s.sub agree start i,move_inside g.dag s.sub agree start j,
    fun q => k (move_inside g.dag r.sub (fun _ _ t => (agree t).symm) start q)⟩

lemma outside_parent (d : Free E) (e : E a b) (t : ¬ Interior E z b) : ¬ Path E z a :=
  fun p => t ⟨.tail p e,fun eq => dag_edge d e (eq.symm ▸ p)⟩

lemma move_outside (d : Free E) (f : Part S E)
    (agree : ∀ ⦃a b⦄, ¬ Interior E z b → (S a b ↔ R a b))
    (stop : ¬ Interior E z v) (p : Path S u v) : Path R u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail (ih (fun h => outside_parent d (f e) stop h.1)) ((agree stop).mp e)

lemma Closed.transport [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (s : Sel E S) (r : Sel E R) (out : ¬ Path E z u)
    (agree : ∀ ⦃a b⦄, ¬ Interior E z b → (S a b ↔ R a b))
    (move : x = y ∨ Path E z x ∧ Path E z y) (p : Path S u x) :
    Path R u y := by
  by_cases t : Path E z x
  · have ty : Path E z y := move.elim (fun e => e ▸ t) And.right
    have uz := (h.trace s.sub p t).resolve_left out
    exact (move_outside g.dag s.sub agree (fun e => e.2 rfl) uz).trans (h.selected r g ty)
  have eq := move.resolve_right (fun q => t q.1)
  subst y
  exact move_outside g.dag s.sub agree (fun e => t e.1) p

lemma Closed.transfer_outside [Fintype V] {a' b' c' : V} (h : Closed E z) (g : Frame E ρ)
    (s : Sel E S) (r : Sel E R)
    (agree : ∀ ⦃u v⦄, ¬ Interior E z v → (S u v ↔ R u v))
    (out : ¬ (Path E z a ∧ Path E z b)) (p : Close S a b c)
    (left : a = a' ∨ Path E z a ∧ Path E z a')
    (right : b = b' ∨ Path E z b ∧ Path E z b')
    (other : c = c' ∨ Path E z c ∧ Path E z c') : Close R a' b' c' := by
  obtain ⟨u,i,j,k⟩ := p
  have un : ¬ Path E z u :=
    fun t => out ⟨t.trans (path_sub s.sub i),t.trans (path_sub s.sub j)⟩
  exact ⟨u,h.transport g s r un agree left i,h.transport g s r un agree right j,
    fun q => k (h.transport g r s un (fun _ _ e => (agree e).symm)
      (other.imp Eq.symm And.symm) q)⟩

lemma Closed.fixed_inside [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (r : Sel E R) (aIn : Path E z (L t.left)) (cIn : Path E z (L t.out))
    (p : Seen E L t) : Seen (Fixed E R (Interior E z)) L t := by
  obtain ⟨S,s,q⟩ := p
  exact ⟨_,r.fixed s _,h.transfer_inside g s (r.compose s _) aIn cIn
    (fun _ _ i => (mixed_in i).symm) q⟩

lemma Closed.fixed_outside [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (r : Sel E R) (out : ¬ (Path E z (L t.left) ∧ Path E z (L t.right))) (p : Seen E L t) :
    Seen (Fixed E R (fun v => ¬ Interior E z v)) L t := by
  obtain ⟨S,s,q⟩ := p
  exact ⟨_,r.fixed s _,h.transfer_outside g s (r.compose s _)
    (fun _ _ i => (mixed_in (P:=fun v => ¬ Interior E z v) i).symm) out q (.inl rfl) (.inl rfl) (.inl rfl)⟩

noncomputable def cluster (E : V → V → Prop) (L : ℕ → V) (z : V) (X : Finset ℕ) : Finset ℕ := by
  classical
  exact X.filter (fun i => Path E z (L i))

@[simp] lemma mem_cluster {i : ℕ} : i ∈ cluster E L z X ↔ i ∈ X ∧ Path E z (L i) := by
  classical
  simp [cluster]

lemma Closed.sn [Fintype V] (h : Closed E z) (g : Frame E ρ)
    (tab : TableOn T X) (p : Meets E L T) : SNSet T (cluster E L z X) := by
  intro t m
  have valid := m.valid tab
  obtain ⟨S,s,q⟩ := p.demand m
  simp only [mem_cluster,valid.1,valid.2.1,valid.2.2.1,true_and]
  constructor
  · rintro ⟨l,o⟩
    by_contra no
    exact conflict s q (h.close g s l o no)
  rintro ⟨r,o⟩
  by_contra no
  exact conflict s q.swap (h.close g s r o no)

lemma Closed.fixed_projection [Fintype V] {i : ℕ} (h : Closed E z) (g : Frame E ρ)
    (r : Sel E R) (label : i ∈ cluster E L z X)
    (valid : t.valid X)
    (diff : ¬ (t.left ∈ cluster E L z X ∧ t.right ∈ cluster E L z X)) (p : Seen E L t) :
    Seen (Fixed E R (fun v => ¬ Interior E z v)) L (t.rename (retract (cluster E L z X) i)) := by
  obtain ⟨S,s,q⟩ := p
  have out : ¬ (Path E z (L t.left) ∧ Path E z (L t.right)) :=
    fun d => diff ⟨mem_cluster.mpr ⟨valid.1,d.1⟩,mem_cluster.mpr ⟨valid.2.1,d.2⟩⟩
  have aux (j : ℕ) : L j = L (retract (cluster E L z X) i j) ∨
      Path E z (L j) ∧ Path E z (L (retract (cluster E L z X) i j)) := by
    unfold retract
    split
    next t => exact .inr ⟨(mem_cluster.mp t).2,(mem_cluster.mp label).2⟩
    exact .inl rfl
  exact ⟨_,r.fixed s _,h.transfer_outside g s (r.compose s _)
    (fun _ _ d => (mixed_in (P:=fun v => ¬ Interior E z v) d).symm) out q
    (aux _) (aux _) (aux _)⟩

end HybridBudget
