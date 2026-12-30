module

public import ReflectiveLevel.Expansion

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

lemma Budget.restrict [Nonempty {i : X // i ≠ x}] (h : Budget T k) : Budget (Minus T x) k := by
  obtain ⟨s,N,b,p,c⟩ := h
  have f : Function.Injective (@Subtype.val X (· ≠ x)) := Subtype.val_injective
  apply budget_of_real ((graph b).pull f) ((mass_eq b).le.trans p)
  rw [shown_pull _ _ f,← display_eq b]
  exact fun _ _ _ t => c _ _ _ t

lemma Run.survives (h : Reflective T) (cf : CherryFree T) (r : Run T k x) :
    CherryFree (Minus T x) := by
  obtain ⟨y,e,A,big,later,_⟩ := r
  have large : 3 ≤ A.card := by unfold sides at big;omega
  intro i j ne
  have ij : i.val ≠ j.val := fun t => ne (Subtype.ext t)
  by_contra! no
  have outside (u : X) (n : u ≠ x) : Guard T i.val j.val u := no ⟨u,n⟩
  obtain ⟨z,hz,zi,zj⟩ := third large i.val j.val
  have yz := link_order h (later _ hz)
  have zx : z ≠ x := fun t => e.strict cf (t ▸ yz)
  have pair : T i.val j.val z := by
    have p := outside _ zx
    exact (h.data.2.2 _ _ _ ⟨ij,zi.symm,zj.symm⟩).resolve_right (fun t => t.elim p.1 p.2)
  have iy : i.val ≠ y := fun t => yz _ (t ▸ pair)
  have jy : j.val ≠ y := fun t => yz _ (t ▸ (h.data.2.1.1 _ _ _ |>.mp pair))
  obtain ⟨a,t⟩ := cf _ _ ij
  by_cases ax : a = x
  · subst a
    have p := outside y e.1.symm
    have m := e.2.2 _ _ i.property iy j.property jy
    exact t.elim
      (fun q => p.1 ((h.data.2.1.1 _ _ _).mpr (m.1.mp ((h.data.2.1.1 _ _ _).mp q))))
      (fun q => p.2 ((h.data.2.1.1 _ _ _).mpr (m.2.1.mp ((h.data.2.1.1 _ _ _).mp q))))
  exact t.elim (outside _ ax).1 (outside _ ax).2

lemma Run.next (r : Run T k x) : Nonempty {i // i ≠ x} := by
  obtain ⟨y,e,_⟩ := r
  exact ⟨y,e.1.symm⟩

lemma Run.reflective (r : Run T k x) (h : Reflective T) : Reflective (Minus T x) := by
  have := r.next
  obtain ⟨k,u⟩ := h
  exact ⟨k,u.pull (@Subtype.val_injective X (· ≠ x))⟩

noncomputable def total {x : X} (M : {i // i ≠ x} → V) (ρ : V) (i : X) : V := by
  classical
  exact if t : i ≠ x then M ⟨i,t⟩ else ρ

lemma total_eq {x : X} (M : {i // i ≠ x} → V) (ρ : V) (t : i ≠ x) :
    total M ρ i = M ⟨i,t⟩ := by simp [total,t]

lemma opened {M : {i // i ≠ x} → V} (g : Real E ρ M)
    (p : Contains (Minus T x) (Shown E M)) :
    Loose E ρ (total M ρ) T x := by
  refine ⟨g.toFrame,?_,?_,?_,?_,?_⟩
  · intro i t;rw [total_eq _ _ t];exact g.route _
  · intro i t;rw [total_eq _ _ t];exact g.leaf _
  · intro i t;rw [total_eq _ _ t];exact g.tip _
  · intro i j t u;rw [total_eq _ _ t,total_eq _ _ u]
    exact fun z => congrArg Subtype.val (g.inj z)
  intro i j l ni nj nl t
  obtain ⟨dt,q⟩ := p ⟨i,ni⟩ ⟨j,nj⟩ ⟨l,nl⟩ t
  refine ⟨⟨fun a => dt.1 (Subtype.ext a),fun a => dt.2.1 (Subtype.ext a),
    fun a => dt.2.2 (Subtype.ext a)⟩,?_⟩
  rw [total_eq _ _ ni,total_eq _ _ nj,total_eq _ _ nl]
  exact q

lemma Stems.pivot (g : Stems E ρ L p) (t : Chain E p i j) (ne : i ≠ j) :
    Pivot E L i j := by
  refine ⟨p i,g.at_label i,?_,fun _ s =>
    (selects s t).tail (s.keeps (g.at_label _) (g.tip _))⟩
  by_contra no
  rcases t.cases_head with eq|⟨u,e,_⟩
  · exact ne eq
  exact g.apart u i (g.thin no e.1 (g.at_label _))

lemma core [Fintype X] {A : Finset X} (nx : ∀ i ∈ A, i ≠ x) :
    ∃ B : Finset {i // i ≠ x}, B.card = A.card ∧ ∀ i ∈ B, i.val ∈ A := by
  classical
  let B := region fun i : {i // i ≠ x} => i.val ∈ A
  have mem {i : {i // i ≠ x}} : i ∈ B ↔ i.val ∈ A := mem_region
  refine ⟨B,?_,fun _ h => mem.mp h⟩
  exact card_bij (fun i _ => i.val) (fun _ h => mem.mp h)
    (fun _ _ _ _ e => Subtype.ext e) (fun i h => ⟨⟨i,nx _ h⟩,mem_region.mpr h,rfl⟩)

lemma Stems.pair [Fintype X] [Fintype V] (g : Stems E ρ L p)
    (small : (region (First E p)).card ≤ sides k)
    {B : Finset X} (big : sides k < B.card) :
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ Chain E p i j := by
  classical
  obtain ⟨A,sub,t,same⟩ := many_to_one (f:=g.base) (B:=region (First E p))
    (A:=B) (fun i _ => mem_region.mpr (g.base_first i)) 1 (by omega)
  have bad := (card_le_one_iff (s:=A)).not.mp t.not_ge
  push Not at bad
  obtain ⟨i,j,a,b,ne⟩ := bad
  rcases g.line (same _ a _ b) with p|p
  · exact ⟨i,sub a,j,sub b,ne,p⟩
  exact ⟨j,sub b,i,sub a,ne.symm,p⟩

lemma run_lift [Fintype X] (h : Reflective T) (cf : CherryFree T) (r : Run T k x)
    (fit : Budget (Minus T x) k) : Budget T k := by
  classical
  have free := r.survives h cf
  obtain ⟨y,e,A,size,down,same⟩ := r
  have nx (i) (hi : i ∈ A) : i ≠ x :=
    fun m => e.strict cf (m ▸ link_order h (down i hi))
  obtain ⟨B,eq,sub⟩ := core nx
  have big : sides k < B.card := by omega
  have many : 2 ≤ Fintype.card {i // i ≠ x} := by
    have t := card_le_univ B
    unfold sides at big
    omega
  obtain ⟨s,N,b,m,d⟩ := fit
  obtain ⟨p,g⟩ := stems b many free d
  rw [display_eq b] at d
  obtain ⟨i,hi,j,hj,ne,line⟩ := g.pair (side_count b m g) big
  have old : Above (Minus T x) i j := fun _ t => g.ordered line _ (d _ _ _ t)
  have order := (same _ (sub _ hi) _ (sub _ hj)).resolve_right (fun q =>
    ne (Above.anti free old (fun l t => link_order h q l.val t)))
  have pivot : Pivot N.Arc (total N.label N.root) i.val j.val := by
    unfold Pivot
    rw [total_eq _ _ i.property,total_eq _ _ j.property]
    exact g.pivot line ne
  exact repeat_label h cf ((mass_eq b).le.trans m) (opened g.toReal d)
    pivot (.head e (down _ (sub _ hi))) i.property.symm order (fun t => ne (Subtype.ext t))

theorem shorten_run {X : Type} [Fintype X] (T : Profile X) (k : ℕ) (x : X)
    (h : Reflective T) (cf : CherryFree T) (r : Run T k x) :
    Reflective (Minus T x) ∧ CherryFree (Minus T x) ∧ (Budget T k ↔ Budget (Minus T x) k) := by
  have := r.next
  exact ⟨r.reflective h,r.survives h cf,⟨Budget.restrict,run_lift h cf r⟩⟩

end ReflectiveLevel
