module

public import ReflectiveLevel.Kernel
public import ReflectiveLevel.Factor

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

theorem code_count (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) :
    Fintype.card (Code X n) = n * (n ^ Fintype.card X * ((n + 1) * (n + 1)) ^ n) := by
  simp [Code]

lemma enc_two {P : V → Prop} (h : Two P) :
    ∃ a b : Option V, ∀ v, a = some v ∨ b = some v ↔ P v := by
  by_cases one : One P
  · by_cases ex : ∃ v, P v
    · obtain ⟨v,hv⟩ := ex
      refine ⟨some v,none,?_⟩
      intro x
      simpa using show v = x ↔ P x from ⟨fun e => e ▸ hv,one hv⟩
    exact ⟨none,none,by push Not at ex;simp [ex]⟩
  obtain ⟨u,v,hu,hv,e⟩ := fail_one one
  refine ⟨some u,some v,?_⟩
  intro w
  simp only [Option.some.injEq]
  exact ⟨by rintro (rfl|rfl) <;> assumption,fun q => (h hu hv q e).imp Eq.symm Eq.symm⟩

lemma encodes (h : Binary N) : ∃ c : Code X s, decode c = N := by
  choose a b edge using fun v => enc_two ((graph h).pin v)
  refine ⟨(N.root,N.label,fun v => (a v,b v)),?_⟩
  have edges : (univ.filter fun p : Fin s × Fin s =>
      a p.2 = some p.1 ∨ b p.2 = some p.1) = N.arcs := by
    ext ⟨u,v⟩
    simpa [Inp,Network.Arc] using edge v u
  unfold decode
  dsimp only
  rw [edges]

theorem complete_test {X : Type} [Fintype X] (T : Profile X) (k : ℕ) :
    TestCap T k ↔ Budget T k := by
  constructor
  · rintro ⟨r,le,c,b,t,h⟩
    exact ⟨_,_,b,t.le.trans le,h⟩
  rintro ⟨s,N,b,m,t⟩
  obtain ⟨c,rfl⟩ := encodes b
  have size := vertexCount b
  refine ⟨_,m,?_⟩
  rw [← size,Nat.add_sub_cancel]
  exact ⟨c,b,rfl,t⟩

theorem verdict_exists {X : Type} [Fintype X] (T : Profile X) (k : ℕ) :
    ∃ answer, Verdict k T answer := by
  classical
  induction eq : Fintype.card X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases large : limit k < Fintype.card X
    · by_cases ex : ∃ x, Run T k x
      · obtain ⟨x,t⟩ := ex
        have lt := Fintype.card_subtype_lt (p:=(· ≠ x)) (x:=x) (fun h => h rfl)
        obtain ⟨a,s⟩ := ih _ (lt.trans_eq eq) (Minus T x) rfl
        exact ⟨a,.step large t s⟩
      exact ⟨false,.reject large (fun x t => ex ⟨x,t⟩)⟩
    exact ⟨decide (TestCap T k),.small (le_of_not_gt large) (by simp)⟩

theorem verdict_correct {X : Type} [Fintype X] (T : Profile X) (k : ℕ) (answer : Bool)
    (h : Reflective T) (cf : CherryFree T) (v : Verdict k T answer) :
    answer = true ↔ Budget T k := by
  induction v with
  | small _ t => exact t.trans (complete_test _ _)
  | reject large stop =>
    refine ⟨fun eq => (Bool.false_ne_true eq).elim,?_⟩
    intro yes
    obtain ⟨x,r⟩ := large_run _ _ h cf yes large
    exact (stop _ r).elim
  | step large r _ ih =>
    obtain ⟨hr,cfr,eq⟩ := shorten_run _ _ _ h cf r
    exact (ih hr cfr).trans eq.symm

lemma local_iff [Fintype X] (h : Reflective T) (tr : SNTrivial T) :
    Local T k ↔ ConsistentCap T k := by
  rw [budget_iff tr]
  change Local T k ↔ Budget T k
  constructor
  · rintro (⟨_,q⟩|⟨big,t⟩)
    · exact (complete_test _ _).mp q
    exact (verdict_correct _ _ _ h (tr.free h.data.2.1 big) t).mp rfl
  intro b
  by_cases sm : Fintype.card X ≤ 2
  · exact .inl ⟨sm,(complete_test _ _).mpr b⟩
  have big := lt_of_not_ge sm
  obtain ⟨a,t⟩ := verdict_exists T k
  have eq := (verdict_correct _ _ _ h (tr.free h.data.2.1 big) t).mpr b
  exact .inr ⟨big,eq ▸ t⟩

theorem level_test {X : Type} [Fintype X] (T : Profile X)
    (h : Reflective T) (H : Hierarchy X) (v : ValidHierarchy T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → Local (Quotient T H A) k := by
  obtain ⟨ne,w,d⟩ := h.data
  have u := uniform_reflection h v
  rw [factor_with_nonempty T w d H v u k,and_iff_right ne]
  have eq (A) (sn : SNSet T A) (big : 2 ≤ A.card) :
      Local (Quotient T H A) k ↔ ConsistentCap (Quotient T H A) k := by
    have n : Node T H A := ⟨w,d,v,sn,big⟩
    exact local_iff (n.inherited u h) n.trivial
  exact ⟨fun p A s t => (eq A s t).mpr (p A s t),
    fun p A s t => (eq A s t).mp (p A s t)⟩

end ReflectiveLevel
