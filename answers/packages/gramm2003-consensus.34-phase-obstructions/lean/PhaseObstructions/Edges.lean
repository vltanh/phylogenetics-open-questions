module
public import PhaseObstructions.Parity
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

variable {v : ℕ} {E : Finset (Fin v × Fin v)} {x y : Fin v} {e f : Fin v × Fin v}

def inc (x : Fin v) (e : Fin v × Fin v) : Prop := x = e.1 ∨ x = e.2

theorem both (h : e.1 < e.2) (h' : x < y) (hx : inc x e) (hy : inc y e) :
    e = (x,y) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x y <;>
    first | exact (Prod.eta _).symm | exfalso; omega

theorem at_vertex : graphMatrix v e x.castSucc = none ↔ inc x e := by
  by_cases he : x = e.1 <;> simp [graphMatrix,inc,x.isLt.ne,Fin.val_inj,he]

theorem at_end (e : Fin v × Fin v) : graphMatrix v e (Fin.last v) = none := by
  simp [graphMatrix]

theorem isolated_bit (x y : Fin v) (hx : inc x f) (hy : ¬inc y f)
    (P : Phase (Fin v × Fin v) (v+1)) :
    ∃ b, allele (graphMatrix v) P f x.castSucc b = true ∧
      allele (graphMatrix v) P f y.castSucc b = false := by
  have hh : graphMatrix v f y.castSucc = some false := by
    simpa [graphMatrix,inc,y.isLt.ne,Fin.val_inj] using hy
  refine ⟨!(P f x.castSucc),?_⟩
  simp only [allele,at_vertex.mpr hx,hh]
  cases P f x.castSucc <;> exact ⟨rfl,rfl⟩

def other (E : Finset (Fin v × Fin v)) (x : Fin v) (e : Fin v × Fin v) : Prop :=
  ∃ f ∈ E, f ≠ e ∧ inc x f

theorem endpoints (h : ∀ e ∈ E, e.1 < e.2) {P : Phase (Fin v × Fin v) (v+1)}
    (hp : fitsPhase rooted (graphMatrix v) E P) (he : e ∈ E)
    (hx : other E e.1 e) (hy : other E e.2 e) :
    (P e e.1.castSucc ^^ P e e.2.castSucc) = true := by
  obtain ⟨a,ha,na,xa⟩ := hx
  obtain ⟨b,hb,nb,yb⟩ := hy
  have ya : ¬inc e.2 a := fun q => na (both (h a ha) (h e he) xa q)
  have xb : ¬inc e.1 b := fun q => nb (both (h b hb) (h e he) q yb)
  obtain ⟨i,ix,iy⟩ := isolated_bit _ _ xa ya P
  obtain ⟨j,jy,jx⟩ := isolated_bit _ _ yb xb P
  refine required hp (Fin.castSucc_lt_castSucc_iff.mpr (h e he)) he
    (at_vertex.mpr (.inl rfl)) (at_vertex.mpr (.inr rfl)) ?_
  rintro ⟨u,w⟩ ht
  cases u <;> cases w <;> try contradiction
  · exact .inr ⟨b,hb,j,Prod.ext jx jy⟩
  exact .inr ⟨a,ha,i,Prod.ext ix iy⟩

theorem glue {d : Fin v → Fin v × Fin v → Bool}
    (hg : ∀ x e, e ∈ E → inc x e → ∀ f ∈ E, inc x f → d x e = d x f) :
    ∃ c : Fin v → Bool, ∀ x e, e ∈ E → inc x e → c x = d x e := by
  have aux (x : Fin v) : ∃ b, ∀ e ∈ E, inc x e → b = d x e := by
    by_cases hx : ∃ e ∈ E, inc x e
    · obtain ⟨e,he,hi⟩ := hx
      exact ⟨d x e,hg x e he hi⟩
    exact ⟨false,fun e he hi => (hx ⟨e,he,hi⟩).elim⟩
  exact Classical.axiomOfChoice aux

theorem to_colour (h : ∀ e ∈ E, e.1 < e.2) (hp : fits rooted (graphMatrix v) E) :
    twoColourable E := by
  obtain ⟨P,hp⟩ := hp
  let d := fun (x : Fin v) e => P e x.castSucc ^^ P e (Fin.last v)
  obtain ⟨c,hc⟩ := glue (E := E) (d := d) fun x e he hx f hf hy =>
    shared hp (Fin.castSucc_lt_last x) he (at_vertex.mpr hx) (at_end e) hf
      (at_vertex.mpr hy) (at_end f)
  have diff (e) (he : e ∈ E) (hx : other E e.1 e) (hy : other E e.2 e) : c e.1 ≠ c e.2 := by
    rw [hc _ _ he (.inl rfl),hc _ _ he (.inr rfl)]
    have eq := endpoints h hp he hx hy
    unfold d
    intro heq
    rw [Bool.xor_left_inj.mp heq,Bool.xor_self] at eq
    contradiction
  let u := fun e : Fin v × Fin v => if other E e.1 e then c e.1 else !(c e.2)
  let a := fun x e => if x = e.1 then u e else !(u e)
  have steady (x e) (he : e ∈ E) (hx : inc x e) (ht : other E x e) : a x e = c x := by
    rcases hx with rfl|rfl
    · simp [a,u,ht]
    simp only [a,ite_eq_right (h e he).ne',u]
    split
    · next h1 =>
        have hn := diff e he h1 ht
        cases h1 : c e.1 <;> cases h2 : c e.2 <;> simp [h1,h2] at hn ⊢
    simp
  have agree (x e) (he : e ∈ E) (hx : inc x e) (f) (hf : f ∈ E) (hy : inc x f) :
      a x e = a x f := by
    by_cases hh : e = f
    · rw [hh]
    rw [steady x e he hx ⟨f,hf,Ne.symm hh,hy⟩,steady x f hf hy ⟨e,he,hh,hx⟩]
  obtain ⟨b,hb⟩ := glue agree
  refine ⟨b,fun e he => ?_⟩
  rw [hb _ _ he (.inl rfl),hb _ _ he (.inr rfl)]
  simp [a,(h e he).ne']

end PhaseObstructions
