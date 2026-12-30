module

public import ReflectiveLevel.Export
public import ReflectiveLevel.ConnectLevel

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {W : Type} {D H : W → W → Prop} {σ : W} {B : Finset X} {M : ↥B → W}
    {i j l : X}
open Sum

lemma split_sel (d : Frame D σ) {G : V ⊕ W → V ⊕ W → Prop}
    (h : Sel (Connect E D x σ) G) :
    ∃ S H, Sel E S ∧ Sel D H ∧ G = Connect S H x σ := by
  let S := fun a b => G (inl a) (inl b)
  let H := fun a b => G (inr a) (inr b)
  have s : Sel E S := by
    refine ⟨fun _ _ e => h.sub e,?_,fun _ _ _ e f => inl.inj (h.one e f)⟩
    intro u v e
    obtain ⟨a|a,t⟩ := h.enter (show Connect E D x σ (inl u) (inl v) from e)
    · exact ⟨a,t⟩
    exact False.elim (h.sub t)
  have t : Sel D H := by
    refine ⟨fun _ _ e => h.sub e,?_,fun _ _ _ e f => inr.inj (h.one e f)⟩
    intro u v e
    obtain ⟨a|a,t⟩ := h.enter (show Connect E D x σ (inr u) (inr v) from e)
    · have eq : v = σ := (h.sub t).2
      exact (no_root d (eq ▸ e)).elim
    exact ⟨a,t⟩
  refine ⟨S,H,s,t,h.eq (connect_sel s t d) ?_⟩
  rintro (a|a) (b|b) e
  · exact e
  · exact h.sub e
  · exact False.elim (h.sub e)
  exact e

structure Ports (E : V → V → Prop) (ρ : V) (L : X → V) : Prop extends Frame E ρ where
  route : ∀ i, Path E ρ (L i)
  leaf : ∀ i v, ¬ E (L i) v
  tip : ∀ i, One (Inp E (L i))

noncomputable def attach (L : X → V) (M : ↥B → W) (i : X) : V ⊕ W := by
  classical
  exact if h : i ∈ B then inr (M ⟨i,h⟩) else inl (L i)

lemma attach_right (hi : i ∈ B) : attach L M i = inr (M ⟨i,hi⟩) := by
  simp [attach,hi]

lemma attach_left (hi : i ∉ B) : attach L M i = inl (L i) := by
  simp [attach,hi]

structure Socket (E : V → V → Prop) (L : X → V) (x : V) (B : Finset X) : Prop where
  sink : ∀ v, ¬ E x v
  eq : ∀ i, L i = x ↔ i ∈ B

lemma attach_ports (g : Ports E ρ L) (d : Real D σ M) (port : Socket E L x B)
    (live : Path E ρ x) : Ports (Connect E D x σ) (inl ρ) (attach L M) := by
  refine ⟨connect_frame g.toFrame d.toFrame live port.sink,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ B
    · rw [attach_right hi]
      exact path_lr.mpr ⟨live,d.route _⟩
    rw [attach_left hi]
    exact path_ll.mpr (g.route _)
  · intro i
    by_cases hi : i ∈ B
    · rw [attach_right hi]
      rintro (a|a) e
      · exact False.elim e
      exact d.leaf _ _ e
    rw [attach_left hi]
    rintro (a|a) e
    · exact g.leaf _ _ e
    exact hi ((port.eq i).mp e.1)
  intro i
  apply by_contra
  change Join (Connect E D x σ) (attach L M i) → False
  by_cases hi : i ∈ B
  · rw [attach_right hi,right_join d.toFrame]
    exact fun j => j (d.tip _)
  rw [attach_left hi,left_join]
  exact fun j => j (g.tip _)

lemma attach_path [Fintype W] (d : Real D σ M) (t : Sel D H)
    (port : Socket E L x B) (u : V) (i : X) :
    Path (Connect S H x σ) (inl u) (attach L M i) ↔ Path S u (L i) := by
  by_cases hi : i ∈ B
  · rw [attach_right hi,path_lr,(port.eq i).mpr hi]
    exact and_iff_left (t.rooted d.toFrame (d.route _))
  rw [attach_left hi,path_ll]

lemma attach_internal [Fintype W] (d : Real D σ M)
    (hi : i ∈ B) (hj : j ∈ B) (hl : l ∈ B) :
    Shown (Connect E D x σ) (attach L M) i j l ↔
      Shown D M ⟨i,hi⟩ ⟨j,hj⟩ ⟨l,hl⟩ := by
  simp only [Shown,attach_right hi,attach_right hj,attach_right hl,DistinctTriple,
    ne_eq,Subtype.mk.injEq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨G,g,p⟩
    obtain ⟨S,H,s,t,rfl⟩ := split_sel d.toFrame g
    obtain ⟨a|a,f,q,k⟩ := p
    · exact (k (path_lr.mpr ⟨(path_lr.mp f).1,t.rooted d.toFrame (d.route _)⟩)).elim
    exact ⟨_,t,a,path_rr.mp f,path_rr.mp q,fun e => k (path_rr.mpr e)⟩
  rintro ⟨H,t,u,f,q,k⟩
  obtain ⟨S,s⟩ := exists_sel E
  exact ⟨_,connect_sel s t d.toFrame,inr u,path_rr.mpr f,path_rr.mpr q,fun e => k (path_rr.mp e)⟩

lemma attach_external [Fintype W] (d : Real D σ M) (port : Socket E L x B)
    (out : ¬ (i ∈ B ∧ j ∈ B ∧ l ∈ B)) :
    Shown (Connect E D x σ) (attach L M) i j l ↔ Shown E L i j l := by
  constructor
  · rintro ⟨dt,G,g,p⟩
    obtain ⟨S,H,s,t,rfl⟩ := split_sel d.toFrame g
    refine ⟨dt,_,s,?_⟩
    obtain ⟨a|a,f,q,k⟩ := p
    · exact ⟨a,(attach_path d t port _ _).mp f,(attach_path d t port _ _).mp q,
        fun h => k ((attach_path d t port _ _).mpr h)⟩
    have inside {b} (r : Path (Connect S H x σ) (inr a) (attach L M b)) : b ∈ B := by
      by_contra no
      rw [attach_left no] at r
      exact path_rl r
    have ii := inside f
    have jj := inside q
    rw [(port.eq i).mpr ii,(port.eq j).mpr jj]
    refine ⟨x,.refl,.refl,?_⟩
    intro h
    rcases h.cases_head with eq|⟨_,e,_⟩
    · exact out ⟨ii,jj,(port.eq l).mp eq.symm⟩
    exact port.sink _ (s.sub e)
  rintro ⟨dt,S,s,u,f,q,k⟩
  obtain ⟨H,t⟩ := exists_sel D
  exact ⟨dt,_,connect_sel s t d.toFrame,inl u,
    (attach_path d t port _ _).mpr f,(attach_path d t port _ _).mpr q,
    fun h => k ((attach_path d t port _ _).mp h)⟩

lemma attach_inj (d : Real D σ M) (h : attach L M i = attach L M j) :
    i = j ∨ (i ∉ B ∧ j ∉ B ∧ L i = L j) := by
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [attach,hi,hj] at h
  · exact .inl (congrArg Subtype.val (d.inj h))
  exact .inr ⟨hi,hj,h⟩

end ReflectiveLevel
