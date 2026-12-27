module

public import BlockCover.ThreePlans

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

lemma Requests.diamond {Ω : Type} {f g c : Requests Ω} {m l : ℕ}
    (a : f.Cost m) (z : g.Separate l) {h : Ω → Prop} (k : c.Refines (g.gate h))
    (e : ∀ w, h w → c.Refines ((f.both g).gate fun v => v ≠ w)) : c.Cost (l + m*l) := by
  intro W u
  obtain ⟨t,j,d⟩ := z
  rw [show l + m*l = (m+1)*l by ring]
  apply slices W t d
  intro i
  obtain ⟨b,r,yes⟩ := k _ ⟨t i,j i,rfl⟩
  obtain ⟨w,p,q⟩ := u _ r
  have member := mem_filter.mpr (show w ∈ W ∧ t i w from ⟨p,(yes _ q).2⟩)
  have low : m ≤ ((W.filter (t i)).erase w).card := by
    apply a
    intro y hy
    obtain ⟨b',r',yes'⟩ := e w (yes _ q).1 _ ⟨_,⟨y,hy,t i,j i,rfl⟩,rfl⟩
    obtain ⟨v,p',q'⟩ := u _ r'
    obtain ⟨n,s,t⟩ := yes' v q'
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨p',t⟩⟩,s⟩
  rw [card_erase_of_mem member] at low
  have := card_pos.mpr (show (W.filter (t i)).Nonempty from ⟨w,member⟩)
  omega

def Sparse (p q r : Prop) := (p ∨ q) ∧ ((p ∧ q) ∨ r)

lemma Sparse.back {p q r : Prop} (s : Sparse p q r) : q ∨ r := s.2.imp_left And.right

namespace Triple
variable {B X Y Z : Network} {x y z m n l : ℕ} {c : Bool} {p q r : Prop}
variable (d : Triple B x X y Y z Z) (t : Table B x y z c)
include d t


lemma lower (a : Exact X m p) (b : Exact Y n q) (h : Exact Z l r)
    (few : Sparse p q r) :
    (tasks (triple B x X y Y z Z) false).Cost (m*n*l) ∧
    ((c = true ∨ Thin m n l ∨ r) →
    (tasks (triple B x X y Y z Z) true).Bound (price c m n l)
      ((p ∧ q) ∧ r ∧ (c = true ∨ Thin m n l))) := by
  let G := triple B x X y Y z Z
  choose O I J K o i j k dec using fun w : Row G => d.decode w.property
  let A := (tasks X true).via (fun w : Row G => ⟨I w,i w⟩)
  let E := (tasks Y true).via (fun w : Row G => ⟨J w,j w⟩)
  let H := (tasks Z true).via (fun w : Row G => ⟨K w,k w⟩)
  let v (w : Row G) := wins B (O w)
  have a' : A.Bound m p := a.lower.via _
  have b' : E.Bound n q := b.lower.via _
  have h' : H.Bound l r := h.lower.via _
  have xy := a'.mul b' few.1
  have full := xy.mul h' few.2
  have mix (s : Bool) (P : Row G → Prop) {T : Network} (u : Occupied B T x y z)
      (g : ∀ w, Reduced B T (O w) s → P w) :
      Requests.Refines (tasks G s) (((A.both E).both H).gate P) := by
    rintro _ ⟨_,⟨_,⟨_,⟨_,⟨U,f,rfl⟩,rfl⟩,_,⟨_,⟨V,j₀,rfl⟩,rfl⟩,rfl⟩,
      _,⟨_,⟨R,t₀,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,d.include_display u.1 f j₀ t₀,rfl⟩,?_⟩
    intro w z
    have ne : T.arcs ≠ ∅ := fun e =>
      d.ne ((empty_root e u.2.1).symm.trans (empty_root e u.2.2.1))
    obtain ⟨q₀,q₁,q₂,q₃⟩ := dec w _ _ _ _ u.1 f j₀ t₀ s (Or.inr ne) z
    exact ⟨g w q₀,⟨q₁ u.2.1,q₂ u.2.2.1⟩,q₃ u.2.2.2⟩
  obtain ⟨T,u,force⟩ := t.mixed
  refine ⟨((full.gate _).refine (mix false (fun _ => True) u (fun _ _ => trivial))).cost,?_⟩
  intro side
  obtain ⟨U,d₁⟩ := exists_display a.binary
  obtain ⟨V,d₂⟩ := exists_display b.binary
  obtain ⟨W,d₃⟩ := exists_display h.binary
  let L := A.gate (fun w => v w = x)
  let R := E.gate (fun w => v w = y)
  let Zed := H.gate (fun w => v w = z)
  have left : Requests.Refines (tasks G true) L := by
    rintro _ ⟨_,⟨_,⟨U',f,rfl⟩,rfl⟩,rfl⟩
    have tx := d.top.tip_display d.first.hole
    refine ⟨_,⟨_,d.include_display tx f d₂ d₃,rfl⟩,?_⟩
    intro w z
    obtain ⟨a₀,a₁,_,_⟩ := dec w _ _ _ _ tx f d₂ d₃ true (Or.inl rfl) z
    exact ⟨(reduced_tip _).mp a₀ rfl,a₁ (by simp)⟩
  have right : Requests.Refines (tasks G true) R := by
    rintro _ ⟨_,⟨_,⟨U',f,rfl⟩,rfl⟩,rfl⟩
    have tx := d.top.tip_display d.y_in
    refine ⟨_,⟨_,d.include_display tx d₁ f d₃,rfl⟩,?_⟩
    intro w z
    obtain ⟨a₀,_,a₁,_⟩ := dec w _ _ _ _ tx d₁ f d₃ true (Or.inl rfl) z
    exact ⟨(reduced_tip _).mp a₀ rfl,a₁ (by simp)⟩
  have bottom : Requests.Refines (tasks G true) Zed := by
    rintro _ ⟨_,⟨_,⟨U',f,rfl⟩,rfl⟩,rfl⟩
    have tx := d.top.tip_display d.z_in
    refine ⟨_,⟨_,d.include_display tx d₁ d₂ f,rfl⟩,?_⟩
    intro w z
    obtain ⟨a₀,_,_,a₁⟩ := dec w _ _ _ _ tx d₁ d₂ f true (Or.inl rfl) z
    exact ⟨(reduced_tip _).mp a₀ rfl,a₁ (by simp)⟩
  let P := (p ∧ q) ∧ r ∧ (c = true ∨ Thin m n l)
  have l₀ : L.Bound m P := (a'.gate _).weaken (fun g => g.1.1)
  have r₀ : R.Bound n P := (b'.gate _).weaken (fun g => g.1.2)
  have z₀ : Zed.Bound l P := (h'.gate _).weaken (fun g => g.2.1)
  have zl : Zed.Apart L := Requests.gates fun w e f => d.xz (f.symm.trans e)
  have zr : Zed.Apart R := Requests.gates fun w e f => d.yz (f.symm.trans e)
  have lr : L.Apart R := Requests.gates fun w e f => d.ne (e.symm.trans f)
  unfold price
  by_cases sm : m*n*l ≤ (if c then n*l+m else m+n)
  · rw [max_eq_right sm]
    cases c with
    | false =>
      have both : Zed.Apart (L ∪ R) := by
        rintro f i g (j|j)
        · exact zl _ i _ j
        exact zr _ i _ j
      exact (z₀.add (l₀.add r₀ lr) both).refine (Requests.join bottom (Requests.join left right))
    | true =>
      obtain ⟨T,s,j,k,g⟩ := t.bottom rfl
      let V := (E.both H).gate (fun w => v w = y)
      have pay : V.Bound (n*l) P := ((b'.mul h' few.back).gate _).weaken
        (fun z => ⟨z.1.2,z.2.1⟩)
      have f : (tasks G true).Refines V := by
        rintro _ ⟨_,⟨_,⟨_,⟨V',d₂,rfl⟩,rfl⟩,_,⟨_,⟨W',d₃,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        refine ⟨_,⟨_,d.include_display s d₁ d₂ d₃,rfl⟩,?_⟩
        intro w z
        obtain ⟨g₀,_,b,c⟩ := dec w _ _ _ _ s d₁ d₂ d₃ true (Or.inl rfl) z
        exact ⟨g _ (o w) g₀,b j,c k⟩
      have vl : V.Apart L := Requests.gates fun w e f => d.ne (f.symm.trans e)
      have zv : Zed.Apart V := Requests.gates fun w e f => d.yz (f.symm.trans e)
      have both : Zed.Apart (V ∪ L) := by
        rintro f i g (j|j)
        · exact zv _ i _ j
        exact zl _ i _ j
      exact (z₀.add (pay.add l₀ vl) both).refine (Requests.join bottom (Requests.join f left))
  rw [max_eq_left (le_of_not_ge sm)]
  by_cases shortcut : c = true
  · let C := ((A.both E).both H).gate (fun w => v w ≠ z)
    have pay : C.Bound (m*n*l) P := (full.gate _).weaken (fun g => ⟨g.1,g.2.1⟩)
    have zv : Zed.Apart C := Requests.gates fun _ e f => f e
    exact (z₀.add pay zv).refine
      (Requests.join bottom (mix true _ u (fun w e => force _ (o w) e shortcut)))
  rw [ite_eq_right shortcut] at sm
  by_cases ab : l = 1
  · let E₀ := (A.both E).gate (fun w => v w ≠ z)
    have ab' : E₀.Bound (m*n) P := (xy.gate _).weaken (fun g => g.1)
    have dis : Zed.Apart E₀ := Requests.gates fun w f g => g f
    have sub : ({x,y} : Finset ℕ) ⊆ B.leaves :=
      insert_subset d.first.hole (singleton_subset_iff.mpr d.y_in)
    obtain ⟨T,t,e⟩ := d.top.any_display sub (insert_nonempty _ _)
    have f : (tasks G true).Refines E₀ := by
      rintro _ ⟨_,⟨_,⟨_,⟨U',a,rfl⟩,rfl⟩,_,⟨_,⟨V',b,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨_,d.include_display t a b d₃,rfl⟩,?_⟩
      intro w h
      obtain ⟨s,c,f,_⟩ := dec w _ _ _ _ t a b d₃ true (Or.inl rfl) h
      refine ⟨?_,c (by simp [e]),f (by simp [e])⟩
      intro j
      have z₁ := (t.binary d.top).reduce_subset (O w)
      have z₂ : wins B (O w) ∈ (T.reduce (O w)).leaves := by
        rw [wins,s.2 rfl,empty_leaves s.1];simp
      have z₃ : z ∈ T.leaves := j ▸ z₁ z₂
      simp [e,d.xz.symm,d.yz.symm] at z₃
    rw [show m*n*l = m*n by rw [ab,mul_one]]
    exact (z₀.add ab' dis).refine (Requests.join bottom f)
  by_cases thin : m = 1 ∨ n = 1
  · obtain ⟨T,U,f,g,tx,tz,uy,uz,no⟩ := t.separate (Bool.eq_false_iff.mpr shortcut)
    let AB := (A.both H).gate (fun w => Reduced B T (O w) true)
    let EB := (E.both H).gate (fun w => Reduced B U (O w) true)
    have ar : p ∨ r := few.2.imp_left And.left
    have ax : AB.Bound (m*l) P :=
      ((a'.mul h' ar).gate _).weaken fun z => ⟨z.1.1,z.2.1⟩
    have by' : EB.Bound (n*l) P :=
      ((b'.mul h' few.back).gate _).weaken fun z => ⟨z.1.2,z.2.1⟩
    have dis : AB.Apart EB := Requests.gates fun w => no _ (o w)
    have a₀ : (tasks G true).Refines AB := by
      rintro _ ⟨_,⟨_,⟨_,⟨U',a,rfl⟩,rfl⟩,_,⟨_,⟨W',b,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨_,d.include_display f a d₂ b,rfl⟩,?_⟩
      intro w h
      obtain ⟨s,c,_,q⟩ := dec w _ _ _ _ f a d₂ b true (Or.inl rfl) h
      exact ⟨s,c tx,q tz⟩
    have b₀ : (tasks G true).Refines EB := by
      rintro _ ⟨_,⟨_,⟨_,⟨V',a,rfl⟩,rfl⟩,_,⟨_,⟨W',b,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨_,d.include_display g d₁ a b,rfl⟩,?_⟩
      intro w h
      obtain ⟨s,_,c,q⟩ := dec w _ _ _ _ g d₁ a b true (Or.inl rfl) h
      exact ⟨s,c uy,q uz⟩
    rw [show l + m*n*l = m*l+n*l by rcases thin with e|e <;> rw [e] <;> ring]
    exact (ax.add by' dis).refine (Requests.join a₀ b₀)
  have thick : ¬Thin m n l := by unfold Thin;tauto
  have good := (side.resolve_left shortcut).resolve_left thick
  refine ⟨Requests.diamond xy.cost (h'.sep good) bottom ?_,fun g =>
    ((g.2.2.resolve_left shortcut) |> thick).elim⟩
  intro w r
  obtain ⟨V,d₄,lost⟩ := t.avoid _ (o w) r
  refine mix true _ d₄ ?_
  rintro w' h rfl
  exact lost h

lemma values (a : Exact X m p) (b : Exact Y n q) (h : Exact Z l r)
    (few : Sparse p q r) :
    Optimal (triple B x X y Y z Z) false false (m*n*l) ∧
    ((c = true ∨ Thin m n l ∨ r) →
    Exact (triple B x X y Y z Z) (price c m n l) ((p ∧ q) ∧ r ∧ (c = true ∨ Thin m n l))) := by
  obtain ⟨u,v⟩ := d.upper t a.toSupply b.toSupply h.toSupply
  obtain ⟨low,z⟩ := d.lower t a b h few
  exact ⟨min_of d.binary u (by simp [mul_assoc]) low,fun e => ⟨v,z e⟩⟩

end Triple
end
end BlockCover
