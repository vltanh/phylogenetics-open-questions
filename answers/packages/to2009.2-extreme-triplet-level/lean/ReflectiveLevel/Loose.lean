module

public import ReflectiveLevel.Bands
public import ReflectiveLevel.Splice

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}
open Sum

structure Loose (E : V → V → Prop) (ρ : V) (L : X → V) (T : Profile X) (x : X) :
    Prop extends Frame E ρ where
  route : ∀ i, i ≠ x → Path E ρ (L i)
  leaf : ∀ i, i ≠ x → ∀ v, ¬ E (L i) v
  tip : ∀ i, i ≠ x → One (Inp E (L i))
  inj : ∀ i j, i ≠ x → j ≠ x → L i = L j → i = j
  needed : ∀ i j l, i ≠ x → j ≠ x → l ≠ x → T i j l → Shown E L i j l

def Pivot (E : V → V → Prop) (L : X → V) (y c : X) :=
  ∃ v, E v (L y) ∧ One (Inp E v) ∧ ∀ S, Sel E S → Path S v (L c)

noncomputable def skipIndex (x y i : X) : X := by
  classical
  exact if i = x then y else i

lemma stay (y : X) (h : i ≠ x) : skipIndex x y i = i := by simp [skipIndex,h]
lemma moved (x y : X) : skipIndex x y x = y := by simp [skipIndex]

lemma avoids (xy : x ≠ y) (i : X) : skipIndex x y i ≠ x := by
  by_cases h : i = x
  · subst i;rw [moved];exact xy.symm
  rw [stay y h];exact h

lemma skips_inj (iy : i ≠ y) (jy : j ≠ y) (e : skipIndex x y i = skipIndex x y j) : i = j := by
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [skipIndex,hi,hj] at e
  · exact hi.trans hj.symm
  · exact (jy e.symm).elim
  · exact (iy e).elim
  exact e

lemma Link.reroute (w : WellFormed T) (f : Link T x y) (iy : i ≠ y) (jy : j ≠ y)
    (ly : l ≠ y) (t : T i j l) : T (skipIndex x y i) (skipIndex x y j) (skipIndex x y l) := by
  obtain ⟨a,b,c⟩ := w.2 _ _ _ t
  by_cases h : i = x
  · subst i
    rw [moved,stay _ a.symm,stay _ b.symm]
    exact (f.2.2 _ _ a.symm jy b.symm ly).1.mp t
  rw [stay _ h]
  by_cases s : j = x
  · subst j
    rw [moved,stay _ c.symm]
    exact (w.1 _ _ _).mpr ((f.2.2 _ _ h iy c.symm ly).1.mp ((w.1 _ _ _).mp t))
  rw [stay _ s]
  by_cases z : l = x
  · subst l
    rw [moved]
    exact (f.2.2 _ _ h iy s jy).2.2.mp t
  rw [stay _ z];exact t

lemma Loose.shift (g : Loose E ρ L T x) (w : WellFormed T) (f : Link T x y) :
    Loose E ρ (L ∘ skipIndex x y) T y := by
  refine ⟨g.toFrame,fun _ _ => g.route _ (avoids f.1 _),fun _ _ => g.leaf _ (avoids f.1 _),
    fun _ _ => g.tip _ (avoids f.1 _),?_,?_⟩
  · exact fun i j a b e => skips_inj a b (g.inj _ _
      (avoids f.1 i) (avoids f.1 j) e)
  intro i j l a b c t
  exact ⟨w.2 _ _ _ t,(g.needed _ _ _ (avoids f.1 i) (avoids f.1 j) (avoids f.1 l)
    (f.reroute w a b c t)).2⟩

lemma shift_along (h : Reflective T) (g : Loose E ρ L T x)
    (pivot : Pivot E L y c) (q : Path (Link T) x a) (no : ¬ Above T y a)
    (yc : Above T y c) : ∃ M, Loose E ρ M T a ∧ Pivot E M y c := by
  induction q with
  | refl => exact ⟨_,g,pivot⟩
  | @tail u v q t ih =>
    have nu : ¬ Above T y u := fun z => no (Above.trans h z t.2.1)
    obtain ⟨M,d,p⟩ := ih nu
    refine ⟨_,d.shift h.data.2.1 t,?_⟩
    have yu : y ≠ u := fun eq => nu (eq ▸ Above.self h.data.2.1 y)
    have cu : c ≠ u := fun eq => nu (eq ▸ yc)
    simp only [Pivot,Function.comp_apply,stay v yu,stay v cu]
    exact p

lemma across_path (h : Reflective T) (q : Path (Link T) y c) (nx : ¬ Above T y x)
    (nz : ¬ Above T y z) : SameMask T y c x z := by
  induction q with
  | refl => exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  | @tail a b p e ih =>
    have na := link_order h p
    have nb := Above.trans h na e.2.1
    exact ih.trans (e.2.2 _ _ (fun r => nx (r.symm ▸ na)) (fun r => nx (r.symm ▸ nb))
      (fun r => nz (r.symm ▸ na)) (fun r => nz (r.symm ▸ nb)))

lemma shift_pair (h : Reflective T) (cf : CherryFree T) (e : Link T x y)
    (q : Path (Link T) y c) (yc : y ≠ c) (t : T x y z) : T y c z := by
  have w := h.data.2.1
  have dt := w.2 _ _ _ t
  have no : ¬ Above T y z := fun r => Above.trans h e.2.1 r _ t
  have cx : c ≠ x := fun r => e.strict cf (r ▸ link_order h q)
  have mask := across_path h q (e.strict cf) no
  have s : T x c z := (w.1 _ _ _).mpr (mask.1.mp ((w.1 _ _ _).mp t))
  exact (e.2.2 _ _ cx yc.symm dt.2.1.symm dt.2.2.symm).1.mp s

lemma shift_lower (h : Reflective T) (cf : CherryFree T) (e : Link T x y)
    (q : Path (Link T) y c) (yc : y ≠ c) (t : T y z x) : z = c ∨ T c z y := by
  by_cases eq : z = c
  · exact .inl eq
  right
  have dt := h.data.2.1.2 _ _ _ t
  by_cases above : Above T y z
  · exact Above.force h.data.2.2 (link_order h q) above ⟨yc,dt.1,Ne.symm eq⟩
  have cx : c ≠ x := fun r => e.strict cf (r ▸ link_order h q)
  have mask := across_path h q (e.strict cf) above
  exact (e.2.2 _ _ cx yc.symm dt.2.2 dt.1.symm).2.2.mp (mask.2.1.mp t)

end ReflectiveLevel
