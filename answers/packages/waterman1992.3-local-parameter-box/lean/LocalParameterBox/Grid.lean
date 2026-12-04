module
public import LocalParameterBox.Keys
public section
noncomputable section
namespace LocalParameterBox
open Set Filter
open scoped Topology

private def Covers (K : Plane → Fin 5 → ℝ) (P Q : Set Plane) : Prop :=
  P ⊆ Q ∧ ∀ q ∈ Q, ∃ p ∈ P, toLex (K q) ≤ toLex (K p)

private def OptionCovers (K : Plane → Fin 5 → ℝ) (P : Set Plane) (r : Option Plane) : Prop :=
  Covers K {p | r = some p} P

private theorem covers_trans {K : Plane → Fin 5 → ℝ} {P Q R : Set Plane}
    (h : Covers K P Q) (k : Covers K Q R) : Covers K P R := by
  refine ⟨h.1.trans k.1, fun r hr => ?_⟩
  obtain ⟨q,hq,hqr⟩ := k.2 r hr
  obtain ⟨p,hp,hpq⟩ := h.2 q hq
  exact ⟨p,hp,hqr.trans hpq⟩

private def prefer (K : Plane → Fin 5 → ℝ) (old : Option Plane) (p : Plane) : Option Plane := by
  classical
  exact match old with
    | none => some p
    | some q => if greater (K p) (K q) then some p else some q

private theorem prefer_cover (K : Plane → Fin 5 → ℝ) (old : Option Plane) (p : Plane) :
    OptionCovers K {q | q = p ∨ old = some q} (prefer K old p) := by
  cases old with
  | none =>
    refine ⟨fun r hr => Or.inl (Option.some.inj hr).symm, fun r hr => ?_⟩
    have he : r = p := hr.elim id (by simp)
    subst r
    exact ⟨p,rfl,le_rfl⟩
  | some q =>
    by_cases he : greater (K p) (K q)
    · have chooseP : prefer K (some q) p = some p := by simp [prefer,he]
      rw [chooseP]
      refine ⟨fun r hr => Or.inl (Option.some.inj hr).symm, fun r hr => ⟨p,rfl,?_⟩⟩
      rcases hr with heq | heq
      · exact heq ▸ le_rfl
      · exact (Option.some.inj heq) ▸ ((greater_lex _ _).mp he).le
    · have chooseQ : prefer K (some q) p = some q := by simp [prefer,he]
      rw [chooseQ]
      refine ⟨fun r hr => Or.inr hr, fun r hr => ⟨q,rfl,?_⟩⟩
      rcases hr with heq | heq
      · exact heq ▸ (le_of_not_gt fun h => he ((greater_lex _ _).mpr h))
      · exact (Option.some.inj heq) ▸ le_rfl

private theorem fold_cover (K : Plane → Fin 5 → ℝ) (L : List Plane) (old : Option Plane) :
    OptionCovers K {q | q ∈ L ∨ old = some q} (L.foldl (prefer K) old) := by
  induction L generalizing old with
  | nil =>
    exact ⟨fun _ h => Or.inr h, fun q h => ⟨q,h.resolve_left (by simp),le_rfl⟩⟩
  | cons p L ih =>
    rw [List.foldl_cons]
    apply covers_trans (ih (prefer K old p))
    have prev := prefer_cover K old p
    constructor
    · rintro r (h | h)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases prev.1 h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · exact Or.inr h
    · rintro r (h | h)
      · rcases List.mem_cons.mp h with he | h
        · rw [he]
          obtain ⟨z,hz,hle⟩ := prev.2 p (Or.inl rfl)
          exact ⟨z,Or.inr hz,hle⟩
        · exact ⟨r,Or.inl h,le_rfl⟩
      · obtain ⟨z,hz,hle⟩ := prev.2 r (Or.inr h)
        exact ⟨z,Or.inr hz,hle⟩

private theorem choose_cover (K : Plane → Fin 5 → ℝ) (L : List Plane) :
    OptionCovers K {s | s ∈ L} (choose K L) := by
  change OptionCovers K _ (L.foldl (prefer K) none)
  simpa using fold_cover K L none

private theorem key_plus (m p : V) (q r : Plane) :
    key m p (plus q r) = key m p q + key m p r := by
  funext i
  fin_cases i <;> simp [key, val, dot, plus, Pi.add_apply, add_mul, Finset.sum_add_distrib] <;> ring

private theorem lex_additive (m p : V) (T : Plane → Plane)
    (hadd : ∀ s t, T (plus s t) = plus (T s) (T t)) (a b r : Plane)
    (h : toLex (key m p (T a)) ≤ toLex (key m p (T b))) :
    toLex (key m p (T (plus a r))) ≤ toLex (key m p (T (plus b r))) := by
  apply le_of_not_gt
  intro he
  obtain ⟨i,heq,hle⟩ := (greater_lex _ _).mpr he
  apply not_lt_of_ge h
  apply (greater_lex _ _).mp
  refine ⟨i,fun j hj => ?_,?_⟩
  · have h' := heq j hj
    simp only [hadd, key_plus, Pi.add_apply, add_left_inj] at h'
    exact h'
  · simp only [hadd, key_plus, Pi.add_apply, add_lt_add_iff_right] at hle
    exact hle

private theorem plus_assoc (p q r : Plane) : plus (plus p q) r = plus p (plus q r) := by
  cases p
  cases q
  cases r
  simp [plus,add_assoc]

private theorem plus_zero (p : Plane) : plus p zero = p := by
  cases p
  simp [plus,zero,Pi.zero_def]

private theorem zero_plus (p : Plane) : plus zero p = p := by
  cases p
  simp [plus,zero,Pi.zero_def]

private def useI (a : Step) : Nat := if a = .right then 0 else 1
private def useJ (a : Step) : Nat := if a = .left then 0 else 1
private def lengthI : List Step → Nat
  | [] => 0
  | a :: as => useI a + lengthI as
private def lengthJ : List Step → Nat
  | [] => 0
  | a :: as => useJ a + lengthJ as
private def lastStep (previous : Step) : List Step → Step
  | [] => previous
  | a :: as => lastStep a as

private theorem lengths_snoc (as : List Step) (a : Step) (previous : Step) :
    lengthI (as ++ [a]) = lengthI as + useI a ∧
    lengthJ (as ++ [a]) = lengthJ as + useJ a ∧ lastStep previous (as ++ [a]) = a := by
  induction as generalizing previous with
  | nil => simp [lengthI,lengthJ,lastStep]
  | cons d ds ih =>
    obtain ⟨e,f,h⟩ := ih d
    simp [lengthI,lengthJ,lastStep,e,f,h,Nat.add_assoc]

private theorem move_bounds (i j : Nat) (as : List Step) :
    as ∈ moves i j ↔ lengthI as ≤ i ∧ lengthJ as ≤ j := by
  induction i,j using moves.induct generalizing as with
  | case1 =>
    cases as with
    | nil => simp [moves,lengthI,lengthJ]
    | cons a as => cases a <;> simp [moves,lengthI,lengthJ,useI,useJ] <;> omega
  | case2 j ih =>
    cases as with
    | nil => simp [moves,lengthI,lengthJ]
    | cons a as => cases a <;> simp [moves,lengthI,lengthJ,useI,useJ,ih] <;> omega
  | case3 i ih =>
    cases as with
    | nil => simp [moves,lengthI,lengthJ]
    | cons a as => cases a <;> simp [moves,lengthI,lengthJ,useI,useJ,ih] <;> omega
  | case4 i j iDiag iLeft iRight =>
    cases as with
    | nil => simp [moves,lengthI,lengthJ]
    | cons a as =>
      cases a <;> simp [moves,lengthI,lengthJ,useI,useJ,iDiag,iLeft,iRight] <;> omega

private theorem walk_snoc (d : α → α → ℝ) (x y : List α) (i j : Nat) (old a : Step)
    (as : List Step) :
    walk d x y i j old (as ++ [a]) =
      plus (walk d x y i j old as)
        (shift (rawAt d x y (i+lengthI as) (j+lengthJ as)) (lastStep old as) a) := by
  induction as generalizing i j old with
  | nil => simp [walk,lengthI,lengthJ,lastStep,plus_zero,zero_plus]
  | cons si ss ih =>
    simp only [List.cons_append,walk,lengthI,lengthJ,lastStep]
    rw [ih, ← plus_assoc]
    congr 1
    congr 1
    congr 1
    · cases si <;> simp [useI,Nat.add_assoc]
    · cases si <;> simp [useJ,Nat.add_assoc]

private inductive Reach (d : α → α → ℝ) (x y : List α) : Nat → Nat → Step → Plane → Prop where
  | reset (i j : Nat) : Reach d x y i j .diag zero
  | diagonal {i j : Nat} {previous : Step} {s : Plane} : Reach d x y i j previous s →
      Reach d x y (i+1) (j+1) .diag (plus s (shift (rawAt d x y i j) previous .diag))
  | left {i j : Nat} {previous : Step} {s : Plane} : Reach d x y i j previous s →
      Reach d x y (i+1) j .left (plus s (shift 0 previous .left))
  | right {i j : Nat} {previous : Step} {s : Plane} : Reach d x y i j previous s →
      Reach d x y i (j+1) .right (plus s (shift 0 previous .right))

private theorem reach_step {d : α → α → ℝ} {x y : List α} {i j : Nat}
    {previous : Step} {s : Plane} (h : Reach d x y i j previous s) (a : Step) :
    Reach d x y (i+useI a) (j+useJ a) a (plus s (shift (rawAt d x y i j) previous a)) := by
  cases a
  · exact Reach.diagonal h
  · simpa [useI,useJ,shift] using Reach.left h
  · simpa [useI,useJ,shift] using Reach.right h

private theorem reach_walk {d : α → α → ℝ} {x y : List α} {i j : Nat}
    {prev : Step} {s : Plane} (h : Reach d x y i j prev s) (as : List Step) :
    Reach d x y (i+lengthI as) (j+lengthJ as) (lastStep prev as)
      (plus s (walk d x y i j prev as)) := by
  induction as generalizing i j prev s with
  | nil => simpa [lengthI,lengthJ,lastStep,walk,plus_zero] using h
  | cons a as ih =>
    have step := ih (reach_step h a)
    cases a <;> simpa [lengthI,lengthJ,lastStep,walk,useI,useJ,plus_assoc,Nat.add_assoc]
      using step

private theorem reach_path {d : α → α → ℝ} {x y : List α} {i j : Nat} {a : Step} {s : Plane}
    (h : Reach d x y i j a s) :
    ∃ p : Path, p.i+lengthI p.steps = i ∧ p.j+lengthJ p.steps = j ∧
      lastStep .diag p.steps = a ∧ summary d x y p = s := by
  induction h with
  | reset i j => exact ⟨⟨i,j,[]⟩,by simp [lengthI,lengthJ,lastStep,summary,walk]⟩
  | @diagonal i j prev s hp ih =>
    obtain ⟨p,hi,hj,hprev,he⟩ := ih
    refine ⟨⟨p.i,p.j,p.steps++[.diag]⟩,?_⟩
    obtain ⟨hi',hj',last⟩ := lengths_snoc p.steps .diag .diag
    simp [hi',hj',last,summary,walk_snoc,hprev,useI,useJ, ← Nat.add_assoc, hi,hj, ← he, summary]
  | @left i j prev s hp ih =>
    obtain ⟨p,hi,hj,hprev,he⟩ := ih
    refine ⟨⟨p.i,p.j,p.steps++[.left]⟩,?_⟩
    obtain ⟨hi',hj',last⟩ := lengths_snoc p.steps .left .diag
    simp [hi',hj',last,summary,walk_snoc,hprev,useI,useJ, ← Nat.add_assoc, hi,hj, ← he, summary,shift]
  | @right i j prev s hp ih =>
    obtain ⟨p,hi,hj,hprev,he⟩ := ih
    refine ⟨⟨p.i,p.j,p.steps++[.right]⟩,?_⟩
    obtain ⟨hi',hj',last⟩ := lengths_snoc p.steps .right .diag
    simp [hi',hj',last,summary,walk_snoc,hprev,useI,useJ, ← Nat.add_assoc, hi,hj, ← he, summary,shift]

private theorem direction_mem (a : Step) : a ∈ dirs := by
  cases a <;> simp [dirs]

private theorem extend_mem (r : ℝ) (f : Step → Option Plane) (a : Step) (p : Plane) :
    p ∈ extend r f a ↔ ∃ prev s, f prev = some s ∧ plus s (shift r prev a) = p := by
  unfold extend
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨prev,_,s,h,e⟩ => ⟨prev,s,h,e⟩,
    fun ⟨prev,s,h,e⟩ => ⟨prev,direction_mem prev,s,h,e⟩⟩

private theorem extend_cover (K : Plane → Fin 5 → ℝ) (P : Step → Set Plane)
    (f : Step → Option Plane) (h : ∀ a, OptionCovers K (P a) (f a))
    (r : ℝ) (a : Step)
    (extendLe : ∀ u v w, toLex (K u) ≤ toLex (K v) →
      toLex (K (plus u w)) ≤ toLex (K (plus v w))) :
    Covers K {p | p ∈ extend r f a} {p | ∃ prev s, s ∈ P prev ∧ plus s (shift r prev a) = p} := by
  constructor
  · intro p hp
    obtain ⟨prev,s,he,rep⟩ := (extend_mem r f a p).mp hp
    exact ⟨prev,s,(h prev).1 he,rep⟩
  · rintro p ⟨prev,s,hs,rfl⟩
    obtain ⟨q,hq,hqle⟩ := (h prev).2 s hs
    exact ⟨_,(extend_mem r f a _).mpr ⟨prev,q,hq,rfl⟩,extendLe _ _ _ hqle⟩

private theorem grid_cover (d : α → α → ℝ) (x y : List α) (K : Plane → Fin 5 → ℝ)
    (extendLe : ∀ u v w, toLex (K u) ≤ toLex (K v) →
      toLex (K (plus u w)) ≤ toLex (K (plus v w))) (i j : Nat) (a : Step) :
    OptionCovers K {s | Reach d x y i j a s} (grid d x y K i j a) := by
  induction i,j,a using grid.induct with
  | case1 i j ih =>
    rw [grid.eq_1]
    apply covers_trans (choose_cover _ _)
    have ext := extend_cover K (fun a => {s | Reach d x y i j a s}) (grid d x y K i j)
      ih (rawAt d x y i j) Step.diag extendLe
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with h | h
      · rw [h]
        exact Reach.reset _ _
      · obtain ⟨prev,p,hr,rfl⟩ := ext.1 h
        exact Reach.diagonal hr
    · intro u hu
      change Reach d x y (i+1) (j+1) .diag u at hu
      cases hu with
      | reset => exact ⟨zero,by simp,le_rfl⟩
      | diagonal h =>
        obtain ⟨u,hu,hle⟩ := ext.2 _ ⟨_,_,h,rfl⟩
        exact ⟨u,List.mem_cons_of_mem _ hu,hle⟩
  | case2 i j h =>
    have bnd : i=0 ∨ j=0 := by
      cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        cases j with
        | zero => exact Or.inr rfl
        | succ j => exact (h i j rfl rfl).elim
    have val : grid d x y K i j .diag = some zero := by
      rcases bnd with he | he
      · simp [he,grid]
      · simp [he,grid]
    rw [val]
    constructor
    · intro s hs
      have he : zero = s := Option.some.inj hs
      exact he ▸ Reach.reset i j
    · intro s hs
      change Reach d x y i j .diag s at hs
      cases hs with
      | reset => exact ⟨zero,rfl,le_rfl⟩
      | diagonal h => simp at bnd
  | case3 i j ih =>
    rw [grid.eq_3]
    apply covers_trans (choose_cover _ _)
    have ext := extend_cover K (fun a => {s | Reach d x y i j a s}) (grid d x y K i j)
      ih 0 Step.left extendLe
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨prev,q,h,rfl⟩ := ext.1 hs
      exact Reach.left h
    · change Reach d x y (i+1) j .left s at hs
      cases hs with
      | left h => exact ext.2 _ ⟨_,_,h,rfl⟩
  | case4 i j ih =>
    rw [grid.eq_4]
    apply covers_trans (choose_cover _ _)
    have ext := extend_cover K (fun a => {s | Reach d x y i j a s}) (grid d x y K i j)
      ih 0 Step.right extendLe
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨prev,q,h,rfl⟩ := ext.1 hs
      exact Reach.right h
    · change Reach d x y i (j+1) .right s at hs
      cases hs with
      | right h => exact ext.2 _ ⟨_,_,h,rfl⟩
  | case5 i j a hdiag hleft hright _ =>
    cases a with
    | diag => exact (hdiag rfl).elim
    | left =>
      cases i with
      | succ i => exact (hleft i rfl rfl).elim
      | zero =>
        have hh : grid d x y K 0 j .left = none := by simp [grid]
        rw [hh]
        refine ⟨?_,?_⟩
        · intro s hs
          change (none : Option Plane) = some s at hs
          cases hs
        · intro s hs
          change Reach d x y 0 j .left s at hs
          cases hs
    | right =>
      cases j with
      | succ j => exact (hright j rfl rfl).elim
      | zero =>
        have hh : grid d x y K i 0 .right = none := by simp [grid]
        rw [hh]
        refine ⟨?_,?_⟩
        · intro s hs
          change (none : Option Plane) = some s at hs
          cases hs
        · intro s hs
          change Reach d x y i 0 .right s at hs
          cases hs

private theorem path_bounds (n m : Nat) (p : Path) :
    p ∈ paths n m ↔ p.i+lengthI p.steps ≤ n ∧ p.j+lengthJ p.steps ≤ m := by
  unfold paths
  simp only [List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,ds,h,rfl⟩
    have h := (move_bounds (n-i) (m-j) ds).mp h
    dsimp
    omega
  · rintro ⟨hi,hj⟩
    refine ⟨p.i,by omega,p.j,by omega,p.steps,?_⟩
    cases p
    exact ⟨(move_bounds _ _ _).mpr ⟨by omega,by omega⟩,rfl⟩

private theorem grid_list_cover (d : α → α → ℝ) (x y : List α) (K : Plane → Fin 5 → ℝ)
    (extendLe : ∀ u v w, toLex (K u) ≤ toLex (K v) →
      toLex (K (plus u w)) ≤ toLex (K (plus v w))) :
    Covers K {s | s ∈ ((List.range (x.length+1)).flatMap fun i =>
        (List.range (y.length+1)).flatMap fun j => dirs.filterMap (grid d x y K i j))}
      {s | ∃ p ∈ paths x.length y.length, summary d x y p = s} := by
  constructor
  · intro s hs
    obtain ⟨i,hi,atI⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,hj,atJ⟩ := List.mem_flatMap.mp atI
    obtain ⟨a,_,he⟩ := List.mem_filterMap.mp atJ
    obtain ⟨p,pi,pj,_,hit⟩ := reach_path ((grid_cover d x y K extendLe i j a).1 he)
    exact ⟨p,(path_bounds _ _ _).mpr ⟨pi ▸ Nat.le_of_lt_succ (List.mem_range.mp hi),
      pj ▸ Nat.le_of_lt_succ (List.mem_range.mp hj)⟩,hit⟩
  · rintro s ⟨p,hp,rfl⟩
    let i := p.i+lengthI p.steps
    let j := p.j+lengthJ p.steps
    let a := lastStep .diag p.steps
    have hreach : Reach d x y i j a (summary d x y p) := by
      have h := reach_walk (Reach.reset (d:=d) (x:=x) (y:=y) p.i p.j) p.steps
      simpa [summary,zero_plus,i,j,a] using h
    obtain ⟨t,ht,hscore⟩ := (grid_cover d x y K extendLe i j a).2 _ hreach
    have bound := (path_bounds _ _ _).mp hp
    exact ⟨t,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le bound.1),
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le bound.2),
        List.mem_filterMap.mpr ⟨a,direction_mem a,ht⟩⟩⟩,hscore⟩

theorem grid_oracle (d : α → α → ℝ) (x y : List α) (m p : V) (T : Plane → Plane)
    (_hzero : T zero = zero) (hadd : ∀ s t, T (plus s t) = plus (T s) (T t)) :
    ∃ s, oracle d x y m p T = some s ∧ wins m p (scores d x y T) s := by
  let K (s : Plane) := key m p (T s)
  let L := (List.range (x.length+1)).flatMap fun i =>
    (List.range (y.length+1)).flatMap fun j => dirs.filterMap (grid d x y K i j)
  have h := covers_trans (choose_cover K L) (grid_list_cover d x y K (lex_additive m p T hadd))
  have zPath : (Path.mk 0 0 []) ∈ paths x.length y.length :=
    (path_bounds _ _ _).mpr (by simp [lengthI,lengthJ])
  have zeroReach : zero ∈ {s | ∃ p ∈ paths x.length y.length, summary d x y p = s} :=
    ⟨⟨0,0,[]⟩,zPath,rfl⟩
  obtain ⟨best,got,_⟩ := h.2 zero zeroReach
  have opt : choose K L = some best := got
  refine ⟨T best,Option.map_eq_some_iff.mpr ⟨best,opt,rfl⟩,?_⟩
  obtain ⟨path,hpath,hbest⟩ := h.1 got
  constructor
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨path,hpath,congrArg T hbest⟩)
  · intro s hs
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨q,hq,le⟩ := h.2 (summary d x y p') ⟨p',hp',rfl⟩
    have eq := Option.some.inj (opt.symm.trans hq)
    intro bogus
    exact (not_lt_of_ge (eq.symm ▸ le)) ((greater_lex _ _).mp bogus)

end LocalParameterBox
