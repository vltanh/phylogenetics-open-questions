module

public import FitchEditing.Addresses
public import FitchEditing.CotreeCode
public import FitchEditing.BinaryCode

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

structure Packet (R : Rel V) (A : Finset V) where
  s : Shape
  lab : s.Leaf → V
  inj : Function.Injective lab
  cover : ∀ x, x ∈ A ↔ ∃ i, lab i = x
  c : Cotree s
  t : MarkedTree s
  ok : c.Fitch
  arcs : ∀ i j, R (lab i) (lab j) = c.arc i j
  marks : ∀ i j, R (lab i) (lab j) = t.xenology i j

variable {A B D : Finset V}

def Packet.Flat (d : Packet R A) :=
  d.c.AllParallel ∧ ∀ i, d.t.active i = false

theorem Packet.mem (d : Packet R A) (i : d.s.Leaf) : d.lab i ∈ A :=
  (d.cover _).mpr ⟨i,rfl⟩

def joinPacket (d : Packet R A) (e : Packet R B)
    (cover : ∀ x, x ∈ D ↔ x ∈ A ∨ x ∈ B)
    (sep : ∀ x, x ∈ A → x ∉ B) (m : Mode) (a b : Bool)
    (ok : (Cotree.fork m d.c e.c).Fitch)
    (cross : ∀ x ∈ A, ∀ y ∈ B, R x y = m.lr ∧ R y x = m.rl)
    (inl : ∀ i, (a || d.t.active i) = m.rl)
    (inr : ∀ j, (b || e.t.active j) = m.lr) : Packet R D where
  s := .fork d.s e.s
  lab := Sum.elim d.lab e.lab
  inj := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (d.inj h)
    · exact False.elim (sep _ (d.mem i) ((e.cover _).mpr ⟨j,h.symm⟩))
    · exact False.elim (sep _ (d.mem j) ((e.cover _).mpr ⟨i,h⟩))
    · exact congrArg Sum.inr (e.inj h)
  cover := by
    intro x
    rw [cover,d.cover,e.cover]
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
    · rintro ⟨i|i,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨i,rfl⟩
  c := .fork m d.c e.c
  t := .fork a b d.t e.t
  ok := ok
  arcs := by
    rintro (i|i) (j|j)
    · exact d.arcs i j
    · exact (cross _ (d.mem i) _ (e.mem j)).1
    · exact (cross _ (d.mem j) _ (e.mem i)).2
    · exact e.arcs i j
  marks := by
    rintro (i|i) (j|j)
    · exact d.marks i j
    · exact (cross _ (d.mem i) _ (e.mem j)).1.trans (inr j).symm
    · exact (cross _ (d.mem j) _ (e.mem i)).2.trans (inl j).symm
    · exact e.marks i j

theorem flat_one (x : V) (h : R x x = false) :
    ∃ d : Packet R {x}, d.Flat := by
  have cover : ∀ y, y ∈ ({x} : Finset V) ↔ ∃ _ : Unit, x = y := by
    intro y
    rw [mem_singleton]
    exact ⟨fun k => ⟨(),k.symm⟩,fun ⟨_,k⟩ => k.symm⟩
  let d : Packet R {x} := ⟨.tip,fun _ => x,fun _ _ _ => Subsingleton.elim ..,cover,.tip,.tip,trivial,
    fun _ _ => h,fun _ _ => h⟩
  exact ⟨d,trivial,fun _ => rfl⟩

theorem flat_packet (n : A.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ A, R x y = false) :
    ∃ d : Packet R A, d.Flat := by
  induction A using Finset.induction_on with
  | empty => exact (not_nonempty_empty n).elim
  | @insert x A hx ih =>
    obtain ⟨d,u,v⟩ := flat_one x (h x (mem_insert_self ..) x (mem_insert_self ..))
    by_cases e : A.Nonempty
    · obtain ⟨f,l,r⟩ := ih e (fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      have cover (y : V) : y ∈ insert x A ↔ y ∈ ({x} : Finset V) ∨ y ∈ A := by simp
      have sep (y : V) (hy : y ∈ ({x} : Finset V)) : y ∉ A := by
        rw [mem_singleton.mp hy]
        exact hx
      have both (a : V) (ha : a ∈ ({x} : Finset V)) (b : V) (hb : b ∈ A) :
          R a b = Mode.parallel.lr ∧ R b a = Mode.parallel.rl :=
        ⟨h a ((cover a).mpr (.inl ha)) b (mem_insert_of_mem hb),
         h b (mem_insert_of_mem hb) a ((cover a).mpr (.inl ha))⟩
      let packet := joinPacket d f cover sep .parallel false false ⟨u,l⟩ both
        (fun i => by rw [v];rfl) (fun j => by rw [r];rfl)
      refine ⟨packet,⟨u,l⟩,?_⟩
      rintro (i|i)
      · change (false || d.t.active i) = false
        rw [v];rfl
      · change (false || f.t.active i) = false
        rw [r];rfl
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact ⟨d,u,v⟩

theorem divide (A : Finset V) (P : V → Prop) (a : ∃ x ∈ A, P x)
    (b : ∃ y ∈ A, ¬P y) :
    ∃ B D : Finset V, B ⊂ A ∧ D ⊂ A ∧ B.Nonempty ∧ D.Nonempty ∧
      (∀ x, x ∈ A ↔ x ∈ B ∨ x ∈ D) ∧ (∀ x, x ∈ B → x ∉ D) ∧
      (∀ x ∈ B, P x) ∧ ∀ x ∈ D, ¬P x := by
  obtain ⟨x,hx,px⟩ := a
  obtain ⟨y,hy,py⟩ := b
  refine ⟨A.filter P,A.filter (fun z => ¬P z),filter_ssubset.mpr ⟨y,hy,py⟩,
    filter_ssubset.mpr ⟨x,hx,not_not.mpr px⟩,⟨x,mem_filter.mpr ⟨hx,px⟩⟩,
    ⟨y,mem_filter.mpr ⟨hy,py⟩⟩,?_,?_,fun _ m => (mem_filter.mp m).2,
    fun _ m => (mem_filter.mp m).2⟩
  · intro z
    by_cases k : P z <;> simp [k]
  · exact fun _ h k => (mem_filter.mp k).2 ((mem_filter.mp h).2)

theorem decode (q : V → List ℕ) (arcs : ∀ x y, R x y = true ↔ ¬ q y <+: q x)
    (n : A.Nonempty) : Nonempty (Packet R A) := by
  have absent (x y : V) (h : q y <+: q x) : R x y = false :=
    Bool.eq_false_iff.mpr (fun e => (arcs x y).mp e h)
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨a,ha,minimal⟩ := exists_min_image A (fun v => (q v).length) n
    by_cases part : ∃ x ∈ A, ¬ q a <+: q x
    · obtain ⟨B,D,b,d,bn,dn,cover,sep,yes,no⟩ :=
        divide A (fun x => q a <+: q x) ⟨a,ha,List.prefix_refl _⟩ part
      obtain ⟨l⟩ := ih B b bn
      obtain ⟨r⟩ := ih D d dn
      refine ⟨joinPacket l r cover sep .series true true ⟨l.ok,r.ok⟩ ?_
        (fun _ => rfl) (fun _ => rfl)⟩
      intro x hx y hy
      have p := yes x hx
      have bad := no y hy
      exact ⟨(arcs x y).mpr (fun e => bad (List.prefix_of_prefix_length_le p e
        (minimal y (d.1 hy)))),(arcs y x).mpr (fun e => bad (p.trans e))⟩
    · have all (x : V) (hx : x ∈ A) : q a <+: q x :=
        by_contra fun h => part ⟨x,hx,h⟩
      by_cases split : ∃ y ∈ A, q y ≠ q a
      · obtain ⟨B,D,b,d,bn,dn,cover,sep,yes,no⟩ :=
          divide A (fun x => q x = q a) ⟨a,ha,rfl⟩ split
        obtain ⟨l,flat,zero⟩ := flat_packet (R := R) bn
          (fun x hx y hy => absent x y (by rw [yes x hx,yes y hy]))
        obtain ⟨r⟩ := ih D d dn
        refine ⟨joinPacket l r cover sep .forward false true
          ⟨l.ok,r.ok,(all_parallel l.c flat).2.1⟩ ?_
          (fun i => by rw [zero];rfl) (fun _ => rfl)⟩
        intro x hx y hy
        have p : q x <+: q y := by rw [yes _ hx];exact all _ (d.1 hy)
        refine ⟨(arcs x y).mpr (fun e => no _ hy ?_),absent y x p⟩
        exact (e.eq_of_length (le_antisymm e.length_le p.length_le)).trans (yes _ hx)
      · have same (x : V) (hx : x ∈ A) : q x = q a :=
          by_contra fun h => split ⟨x,hx,h⟩
        obtain ⟨l,_⟩ := flat_packet (R := R) n
          (fun x hx y hy => absent x y (by rw [same x hx,same y hy]))
        exact ⟨l⟩

/-- `lem:build` A nonempty code family has a binary tree and a Fitch cotree with bijective labels. -/
theorem coded_models [Fintype V] [Nonempty V] (h : Coded R) :
    Binary R ∧ FitchRelation R := by
  obtain ⟨q,arc⟩ := h
  obtain ⟨d⟩ := decode q arc univ_nonempty
  let lab := Equiv.ofBijective d.lab ⟨d.inj,fun x => (d.cover x).mp (mem_univ _)⟩
  exact ⟨⟨d.s,lab,d.t,d.marks⟩,⟨d.s,lab,d.c,d.ok,d.arcs⟩⟩

/-- `thm:models` Marked addresses, binary edge labels and Fitch cotrees describe the same finite nonempty relations. -/
theorem models_iff [Fintype V] [Nonempty V] (R : Rel V) :
    (Explained R ↔ Binary R) ∧ (Explained R ↔ FitchRelation R) := by
  rw [addresses_iff]
  exact ⟨⟨fun h => (coded_models h).1,binary_coded⟩,⟨fun h => (coded_models h).2,cotree_coded⟩⟩

end FitchEditing
