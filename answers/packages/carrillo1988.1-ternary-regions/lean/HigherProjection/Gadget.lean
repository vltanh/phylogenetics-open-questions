module
public import HigherProjection.Budget
public section
namespace HigherProjection
variable {V : Type*}

private theorem negation (x : V → Bool) (l : Literal V) : encode x (opposite l) = !val x l := by
  obtain ⟨v,b⟩ := l; cases b <;> simp [opposite,encode,val]

/-- Both constant endpoints belong to every table. -/
theorem endpoints (F : List (Clause V)) (b : Bool) : legal F (fun _ => b) := by
  intro C _
  cases C <;> cases b <;> simp [allowed]

theorem encoded_iff (F : List (Clause V)) (x : V → Bool) :
    legal F (encode x) ↔ Sat F x := by
  constructor
  · intro h C hc
    have cl := h _ (.clause C hc)
    change encode x (opposite C.1)=true → val x C.2.1=true ∨ val x C.2.2=true at cl
    rw [negation] at cl
    cases b : val x C.1
    · exact Or.inr (cl (by simp [b]))
    · exact Or.inl rfl
  · intro sat C h
    cases h with
    | lower q => simp [allowed,encode]
    | upper q => simp [allowed,encode]
    | choose v => cases eq : x v <;> simp [allowed,encode,val,eq]
    | exclude v => cases eq : x v <;> simp [allowed,encode,val,eq]
    | clause C hc =>
      change encode x (opposite C.1)=true → val x C.2.1=true ∨ val x C.2.2=true
      rw [negation]; intro neg
      rcases sat C hc with yes | yes
      · simp [yes] at neg
      · exact yes

private theorem decode {F : List (Clause V)} {m : Wire V → Bool} (mid : middle F m) :
    m = encode (fun v => m (.atom v true)) := by
  obtain ⟨ok,not0,not1⟩ := mid
  have lo : m .lo=false := by
    cases h : m .lo
    · rfl
    · exact False.elim (not1 (funext (fun q => ok _ (.lower q) h)))
  have hi : m .hi=true := by
    cases h : m .hi
    · apply False.elim; apply not0; funext q
      cases eq : m q
      · rfl
      · exact Bool.noConfusion ((ok _ (.upper q) eq).symm.trans h)
    · rfl
  funext q
  cases q with
  | lo => exact lo
  | hi => exact hi
  | atom v b =>
    cases b with
    | true => simp [encode,val]
    | false =>
      have choose := ok _ (.choose v) hi
      have exclude := ok _ (.exclude v)
      change m (.atom v true)=true → m (.atom v false)=true → m .lo=true at exclude
      cases p : m (.atom v true) <;> cases n : m (.atom v false) <;>
        simp_all [encode,val]

private theorem is_middle {F : List (Clause V)} {x : V → Bool} (sat : Sat F x) :
    middle F (encode x) := by
  refine ⟨(encoded_iff _ _).mpr sat,?_,?_⟩
  · intro e; exact Bool.noConfusion (congrFun e .hi)
  · intro e; exact Bool.noConfusion (congrFun e .lo)

/-- Every intermediate permitted successor corresponds to one assignment, uniquely. -/
theorem intermediate_iff (F : List (Clause V)) (m : Wire V → Bool) :
    middle F m ↔ ∃! x, Sat F x ∧ m=encode x := by
  constructor
  · intro mid
    let x := fun v => m (.atom v true)
    have em : m=encode x := decode mid
    refine ⟨x,⟨(encoded_iff _ _).mp (em ▸ mid.1),em⟩,?_⟩
    rintro y ⟨_,ey⟩
    funext v; have eq := congrFun ey (.atom v true)
    simpa [x,encode,val] using eq.symm
  · rintro ⟨x,⟨sat,rfl⟩,_⟩
    exact is_middle sat

/-- Distinct intermediate masks are incomparable, even though both terminals
are comparable to all of them. -/
theorem middle_order (F : List (Clause V)) (m n : Wire V → Bool)
    (hm : middle F m) (hn : middle F n) (le : ∀ r, m r=true → n r=true) : m=n := by
  obtain ⟨x,⟨_,rfl⟩,_⟩ := (intermediate_iff _ _).mp hm
  obtain ⟨y,⟨_,rfl⟩,_⟩ := (intermediate_iff _ _).mp hn
  have eq : x=y := by
    funext v
    have a := le (.atom v true)
    have b := le (.atom v false)
    cases hx : x v <;> cases hy : y v <;> simp_all [encode,val]
  rw [eq]

/-- Every admissible full path is direct or goes through exactly one encoded
satisfying assignment. All of those paths exist. -/
theorem complete_paths (F : List (Clause V)) (vs : List (Wire V → Bool)) :
    Path F (fun _ => false) vs ↔ vs=[] ∨ ∃ x, Sat F x ∧ vs=[encode x] := by
  constructor
  · intro path
    cases path with
    | stop _ => exact Or.inl rfl
    | @via u v vs first mid tail =>
      obtain ⟨x,⟨sat,ev⟩,_⟩ := (intermediate_iff _ _).mp mid
      cases tail with
      | stop _ => exact Or.inr ⟨x,sat,by rw [ev]⟩
      | via step second _ => exact False.elim (step.1 (middle_order _ _ _ mid second step.2))
  · rintro (rfl | ⟨x,sat,rfl⟩)
    · apply Path.stop; exact ⟨fun eq => Bool.noConfusion (congrFun eq .hi),by simp⟩
    · have mid := is_middle sat
      exact .via ⟨Ne.symm mid.2.1,by simp⟩ mid (.stop ⟨mid.2.2,by simp⟩)

end HigherProjection
