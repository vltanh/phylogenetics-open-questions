module

public import ReflectiveLevel.Ancestors
public import ReflectiveLevel.Spine
public import ReflectiveLevel.Bypass

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

structure Design (n r : ℕ) where
  root : Fin n
  p : Fin n → Fin n
  q : Fin n → Fin n
  age : Fin n → ℕ
  fst : Fin n → Fin n
  snd : Fin n → Fin n
  name : Fin 5 → Fin n
  site : Fin r → Fin n
  slot : Fin n → Fin r

namespace Design

variable {n r : ℕ} {D : Design n r} {u v : Fin n}

def Arc (D : Design n r) (u v : Fin n) :=
  v ≠ D.root ∧ (u = D.p v ∨ u = D.q v)

def branch (D : Design n r) (code : Fin r → Bool) (v : Fin n) :=
  if code (D.slot v) then D.q v else D.p v

def valid (D : Design n r) : Prop :=
  (∀ v, v ≠ D.root →
    D.age (D.p v) < D.age v ∧ D.age (D.q v) < D.age v ∧
    (v = D.fst (D.p v) ∨ v = D.snd (D.p v)) ∧ (v = D.fst (D.q v) ∨ v = D.snd (D.q v)) ∧
    (D.p v ≠ D.q v → D.site (D.slot v) = v ∧ D.fst v = D.snd v)) ∧
  (∀ i j, D.name i = D.name j → i = j) ∧
  (∀ i, D.p (D.name i) = D.q (D.name i)) ∧
  ∀ i v, v ≠ D.root → D.name i ≠ D.p v ∧ D.name i ≠ D.q v

instance (D : Design n r) : Decidable D.valid := by
  unfold valid
  infer_instance

lemma valid.lt (h : D.valid) (e : D.Arc u v) : D.age u < D.age v := by
  obtain ⟨a,b,_⟩ := h.1 v e.1
  rcases e.2 with rfl|rfl <;> assumption

lemma valid.live (h : D.valid) (v : Fin n) : Path D.Arc D.root v := by
  induction eq : D.age v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases vr : v = D.root
    · rw [vr]
    exact .tail (ih _ ((h.1 v vr).1.trans_eq eq) _ rfl) ⟨vr,.inl rfl⟩

lemma valid.children (h : D.valid) (e : D.Arc u v) : v = D.fst u ∨ v = D.snd u := by
  obtain ⟨_,_,a,b,_⟩ := h.1 v e.1
  rcases e.2 with rfl|rfl <;> assumption

lemma joins {v} (j : Join D.Arc v) : v ≠ D.root ∧ D.p v ≠ D.q v := by
  obtain ⟨a,b,e,t,ne⟩ := fail_one j
  exact ⟨e.1,fun eq => ne ((e.2.elim id (fun p => p.trans eq.symm)).trans
    (t.2.elim id (fun p => p.trans eq.symm)).symm)⟩

lemma valid.hybrid (h : D.valid) (j : Join D.Arc v) :
    D.site (D.slot v) = v ∧ D.fst v = D.snd v :=
  (h.1 v (joins j).1).2.2.2.2 (joins j).2

lemma valid.graph (h : D.valid) : Real D.Arc D.root D.name := by
  refine ⟨⟨increasing_free D.age (fun _ _ e => h.lt e),fun _ _ _ => h.live _,
    fun v => pair_two _ _ (fun _ e => e.2),
    fun v => pair_two _ _ (fun _ e => h.children e),?_⟩,fun _ => h.live _,?_,?_,fun _ _ => h.2.1 _ _⟩
  · intro v j a b p q
    have eq := (h.hybrid j).2
    exact ((h.children p).elim (fun e => e.trans eq) id).trans
      ((h.children q).elim (fun e => e.trans eq) id).symm
  · intro i v e
    exact e.2.elim (h.2.2.2 i v e.1).1 (h.2.2.2 i v e.1).2
  intro i
  by_contra j
  exact (joins j).2 (h.2.2.1 i)

lemma valid.cost (h : D.valid) : mass D.Arc ≤ r := by
  refine le_trans (card_le_card ?_) (le_trans (card_image_le (f:=D.site) (s:=univ)) ?_)
  · intro v hv
    exact mem_image.mpr ⟨_,mem_univ _,(h.hybrid (mem_joins.mp hv)).1⟩
  simp

lemma sel (D : Design n r) (code : Fin r → Bool) :
    Sel D.Arc (TreeEdge (D.branch code) D.root) := by
  refine ⟨?_,fun _ v e => ⟨_,e.1,rfl⟩,fun _ _ _ x y => x.2.trans y.2.symm⟩
  rintro u v ⟨t,rfl⟩
  refine ⟨t,?_⟩
  unfold branch
  split
  · exact .inr rfl
  exact .inl rfl

lemma valid.cover (h : D.valid) {S} (s : Sel D.Arc S) :
    ∃ code, S = TreeEdge (D.branch code) D.root := by
  classical
  let code : Fin r → Bool := fun i => decide (S (D.q (D.site i)) (D.site i))
  refine ⟨code,s.eq (D.sel code) ?_⟩
  intro u v e
  have t := s.sub e
  refine ⟨t.1,?_⟩
  by_cases eq : D.p v = D.q v
  · simp [branch,eq,t.2.elim (fun p => p.trans eq) id]
  have site := ((h.1 v t.1).2.2.2.2 eq).1
  simp only [branch,code,site,decide_eq_true_eq]
  split
  next g => exact s.one e g
  next g => exact t.2.resolve_right (fun p => g (p ▸ e))

def test (D : Design n r) (a b c : Fin 5) : Bool := by
  let chain (f : Fin r → Bool) (i : Fin 5) :=
    ancestors (D.branch f) D.root (D.age (D.name i)) (D.name i)
  exact decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ code, splitMask (chain code a) (chain code b) (chain code c) = true)

lemma valid.test_iff (h : D.valid) (a b c) : D.test a b c = true ↔ Shown D.Arc D.name a b c := by
  simp only [test,decide_eq_true_eq]
  have bound (f : Fin r → Bool) (v) (ne : v ≠ D.root) :
      D.age (D.branch f v) < D.age v :=
    h.lt ((D.sel f).sub ⟨ne,rfl⟩)
  constructor
  · rintro ⟨ab,ac,bc,f,t⟩
    exact ⟨⟨ab,ac,bc⟩,_,D.sel f,(close_iff_bit (bound f) _ _ _).mpr t⟩
  rintro ⟨⟨ab,ac,bc⟩,S,s,p⟩
  obtain ⟨f,rfl⟩ := h.cover s
  exact ⟨ab,ac,bc,f,(close_iff_bit (bound f) _ _ _).mp p⟩

end Design

end ReflectiveLevel
