module

public import IncompleteDistance.Comb

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {U : Tree n a} {S : Clade n} {E : Mask n} {ε : ℝ} {g : ℝ} {x y z r : Fin n}

private def Bounded (T U : Tree n a) (r : Fin n) (E : Mask n) (ε : ℝ) (i j : Fin n) :=
  observed E i j ∨ i = r ∨ j = r → |T.distance i j - U.distance i j| ≤ 2*ε

private theorem flip (h : Bounded T U r E ε x y) : Bounded T U r E ε y x := by
  unfold Bounded at *
  rw [T.distance_symm,U.distance_symm,observed_comm]
  tauto

private theorem quartet_close
    (ax : Bounded T U r E ε a x) (ay : Bounded T U r E ε a y)
    (az : Bounded T U r E ε a z) (xy : Bounded T U r E ε x y)
    (xz : Bounded T U r E ε x z) (yz : Bounded T U r E ε y z) :
    CloseOn T U {z,y,x} r E ε := by
  have xa := flip ax
  have ya := flip ay
  have za := flip az
  have yx := flip xy
  have zx := flip xz
  have zy := flip yz
  intro i hi j hj ne
  change Bounded T U r E ε i j
  simp at hi hj
  grind

private theorem separation (nd : [a,x,y,z].Nodup) (hg : 0 < g)
    {b X Y Z : ℝ} (hb : g ≤ b) (hX : b+2*g ≤ X) (hY : b+g ≤ Y) (hZ : b+2*g ≤ Z)
    (ax : observed E a x ∨ a = r ∨ x = r → |7*g-X| ≤ 2*ε)
    (ay : observed E a y ∨ a = r ∨ y = r → |7*g-Y| ≤ 2*ε)
    (az : observed E a z ∨ a = r ∨ z = r → |7*g-Z| ≤ 2*ε)
    (xy : observed E x y ∨ x = r ∨ y = r → |8*g-(X+Y-2*b)| ≤ 2*ε)
    (xz : observed E x z ∨ x = r ∨ z = r → |10*g-(X+Z-2*(b+g))| ≤ 2*ε)
    (yz : observed E y z ∨ y = r ∨ z = r → |10*g-(Z+Y-2*b)| ≤ 2*ε) :
    Witness a {z,y,x} r E g ε := by
  obtain ⟨T,q⟩ := quartetExists (b := 2*g) (X := 7*g) (Y := 7*g) (Z := 7*g)
    nd hg (by linarith) (by linarith) (by linarith) (by linarith)
  have nd' : [a,x,z,y].Nodup := by simp at nd ⊢; grind
  obtain ⟨U,w⟩ := quartetExists nd' hg hb hX hZ hY
  obtain ⟨_,tx,ty,tz,t1,t2,t3⟩ := q.info nd
  obtain ⟨_,ux,uz,uy,u2,u1,u3⟩ := w.info nd'
  have fw := w.frame
  rw [insert_comm] at fw
  refine ⟨T,U,q.frame,fw,?_,quartet_close ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro eq
    have h := w.frame.nested _ (eq ▸ q.pair) _ w.pair
    simp at nd
    have hx : x ∈ ({y,x} : Clade n) := by simp
    have hx' : x ∈ ({z,x} : Clade n) := by simp
    rcases h with h|h|h
    · have := h (mem_insert_self _ _)
      simp at this
      grind
    · have := h (mem_insert_self _ _)
      simp at this
      grind
    · exact disjoint_left.mp h hx hx'
  · unfold Bounded; rwa [tx,ux]
  · unfold Bounded; rwa [ty,uy]
  · unfold Bounded; rwa [tz,uz]
  · have e : T.distance x y = 8*g := by linarith
    unfold Bounded; rwa [e,u1]
  · have e : T.distance x z = 10*g := by linarith
    unfold Bounded; rwa [e,u2]
  · have e : T.distance y z = 10*g := by linarith
    unfold Bounded; rwa [e,U.distance_symm y z,u3]

private theorem different (hn : 4 ≤ n) (i j k : Fin n) :
    ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_contra! bad
  have sub : (univ : Clade n) ⊆ {i,j,k} := by
    intro u _
    specialize bad u
    simp
    grind
  have h := card_le_card sub
  rw [card_univ,Fintype.card_fin] at h
  have h1 := card_insert_le i ({j,k} : Clade n)
  have h2 := card_insert_le j ({k} : Clade n)
  rw [card_singleton] at h2
  omega

private theorem extra_leaf (hn : 4 ≤ n) (h : [a,x,y].Nodup) :
    ∃ z : Fin n, [a,x,y,z].Nodup := by
  obtain ⟨i,hi⟩ := different hn a x y
  exact ⟨i,by simp at h ⊢; grind⟩

private theorem extra_pair (hn : 4 ≤ n) (ne : z ≠ a) :
    ∃ x y : Fin n, [a,x,y,z].Nodup := by
  obtain ⟨i,hi⟩ := different hn a z z
  obtain ⟨j,hj⟩ := different hn a z i
  exact ⟨i,j,by simp; grind⟩

private theorem exact_fail1 (hg : 0 < g) (nd : [a,x,y,z].Nodup)
    (xy : ¬ observed E x y) (xz : ¬ observed E x z) :
    Witness a {z,y,x} a E g 0 := by
  apply separation (b := 2*g) (X := 7*g) (Y := 7*g) (Z := 7*g) nd hg
  all_goals try linarith
  all_goals intro h; first | (rw [abs_le]; constructor <;> linarith) | (simp at nd; grind)

private theorem exact_fail2 (hg : 0 < g) (nd : [a,x,y,z].Nodup)
    (ay : ¬ observed E a y) (az : ¬ observed E a z) :
    Witness a {z,y,x} x E g 0 := by
  apply separation (b := 2*g) (X := 7*g) (Y := 5*g) (Z := 9*g) nd hg
  all_goals try linarith
  all_goals intro h; first | (rw [abs_le]; constructor <;> linarith) | (simp at nd; grind)

private theorem exact_fail3 (hg : 0 < g) (nd : [a,x,y,z].Nodup)
    (ay : ¬ observed E a y) (xy : ¬ observed E x y) :
    Witness a {z,y,x} z E g 0 := by
  apply separation (b := g) (X := 7*g) (Y := 5*g) (Z := 7*g) nd hg
  all_goals try linarith
  all_goals intro h; first | (rw [abs_le]; constructor <;> linarith) | (simp at nd; grind)

private theorem missingInterior (hg : 0 < g) (nd : [a,x,y,z].Nodup)
    (xy : ¬ observed E x y) : Witness a {z,y,x} a E g (g/4) := by
  apply separation (b := 7*g/4) (X := 15*g/2) (Y := 13*g/2) (Z := 15*g/2) nd hg
  all_goals try linarith
  all_goals intro h; first | (rw [abs_le]; constructor <;> linarith) | (simp at nd; grind)

private theorem missingAnchor (hg : 0 < g) (nd : [a,x,y,z].Nodup)
    (az : ¬ observed E a z) : Witness a {z,y,x} y E g (g/4) := by
  apply separation (b := 11*g/4) (X := 15*g/2) (Y := 13*g/2) (Z := 19*g/2) nd hg
  all_goals try linarith
  all_goals intro h; first | (rw [abs_le]; constructor <;> linarith) | (simp at nd; grind)

private theorem completeMask (hg : 0 < g) (nd : [a,x,y,z].Nodup) :
    Witness a {z,y,x} a univ g (g/2) := by
  apply separation (b := 2*g) (X := 7*g) (Y := 6*g) (Z := 8*g) nd hg
  all_goals try linarith
  all_goals intro h; rw [abs_le]; constructor <;> linarith

theorem forkAmbiguity (hn : 4 ≤ n) (a : Fin n) (hg : 0 < g)
    (nm : ¬ matchingMissing E) :
    ∃ T U : Tree n a, T.Valid g ∧ U.Valid g ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance 0 := by
  unfold matchingMissing at nm
  push Not at nm
  obtain ⟨i,j,k,nd,ij,ik⟩ := nm
  by_cases ia : i = a
  · subst i
    obtain ⟨l,hl⟩ := extra_leaf hn nd
    have h := exact_fail2 (x := l) hg (by simp at hl ⊢; grind) ij ik
    simpa using h.full (by simp) hg le_rfl
  by_cases ja : j = a
  · subst j
    obtain ⟨l,hl⟩ := extra_leaf (a := a) (x := k) (y := i) hn (by simp at nd ⊢; grind)
    have h := exact_fail3 hg hl (fun p => ij (observed_comm.mp p))
      (fun p => ik (observed_comm.mp p))
    simpa using h.full (by simp) hg le_rfl
  by_cases ka : k = a
  · subst k
    obtain ⟨l,hl⟩ := extra_leaf (a := a) (x := j) (y := i) hn (by simp at nd ⊢; grind)
    have h := exact_fail3 hg hl (fun p => ik (observed_comm.mp p))
      (fun p => ij (observed_comm.mp p))
    simpa using h.full (by simp) hg le_rfl
  have h := exact_fail1 (a := a) hg (by simp at nd ⊢; grind) ij ik
  simpa using h.full (by simp) hg le_rfl

theorem missingAmbiguity (hn : 4 ≤ n) (a : Fin n) (hg : 0 < g) (miss : ¬ complete E) :
    ∃ T U : Tree n a, T.Valid g ∧ U.Valid g ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (2*(g/4)) := by
  unfold complete at miss
  push Not at miss
  obtain ⟨i,j,ne,o⟩ := miss
  by_cases ia : i = a
  · subst i
    obtain ⟨x,y,nd⟩ := extra_pair hn (Ne.symm ne)
    exact (missingAnchor hg nd o).full (by simp) hg (by linarith)
  by_cases ja : j = a
  · subst j
    obtain ⟨x,y,nd⟩ := extra_pair hn ne
    exact (missingAnchor hg nd (fun e => o (observed_comm.mp e))).full (by simp) hg
      (by linarith)
  obtain ⟨z,nd⟩ := extra_leaf (a := a) (x := i) (y := j) hn (by simp; grind)
  exact (missingInterior hg nd o).full (by simp) hg (by linarith)

theorem fullAmbiguity (hn : 4 ≤ n) (a : Fin n) (hg : 0 < g) :
    ∃ T U : Tree n a, T.Valid g ∧ U.Valid g ∧ T.clades ≠ U.clades ∧
      noise univ T.distance U.distance (2*(g/2)) := by
  obtain ⟨z,hz,_⟩ := different hn a a a
  obtain ⟨x,y,nd⟩ := extra_pair hn hz
  exact (completeMask hg nd).full (by simp) hg (by linarith)

end IncompleteDistance
