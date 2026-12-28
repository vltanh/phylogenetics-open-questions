module
public import TreeNet.Maps

@[expose] public section
namespace TreeNet.Gene

universe u v
variable {V : Type u} {E : Type v}

theorem at_root_or_below {T : Gene V} (x : Address T) :
    x=Address.here ∨ Above .here x := by
  cases x with
  | here => exact Or.inl rfl
  | child j y => exact Or.inr (.through j y)

theorem rule_weak (N : Network V E) {a b p q} (r : AncestorRule N a b p q) : N.Weak p q := by
  unfold AncestorRule at r
  split at r
  · exact r
  · exact Or.inr r

theorem rule_trans (N : Network V E) {a b c p q r}
    (x : AncestorRule N a b p q) (y : AncestorRule N b c q r) : AncestorRule N a c p r := by
  by_cases da : a=some .duplication <;> by_cases dc : c=some .duplication
  · simpa [AncestorRule,da,dc] using N.weak_trans (rule_weak N x) (rule_weak N y)
  · have sy : N.Strict q r := by simpa [AncestorRule,dc] using y
    simpa [AncestorRule,dc] using N.weak_strict_trans (rule_weak N x) sy
  · have sx : N.Strict p q := by simpa [AncestorRule,da] using x
    simpa [AncestorRule,da] using N.strict_weak_trans sx (rule_weak N y)
  · have sx : N.Strict p q := by simpa [AncestorRule,da] using x
    simpa [AncestorRule,da] using N.strict_weak_trans sx (rule_weak N y)

theorem not_dup_root {N : Network V E} {T : Gene V} {m : Maps E T}
    (valid : Valid N T m) (kind : rootEvent T ≠ some .duplication) :
    ∃ v, root m = .inl v := by
  cases T with
  | leaf v => exact ⟨v,valid⟩
  | node ev k children =>
    rcases m with ⟨p,sub⟩
    cases ev with
    | duplication => exact False.elim (kind rfl)
    | speciation =>
      rcases p with val|arc
      · exact ⟨val,rfl⟩
      · exact False.elim valid.1

theorem adjacent_rule (N : Network V E) {ev p} {T : Gene V} {m : Maps E T}
    (a : Allowed ev p) (valid : Valid N T m) (down : Lower N ev p (root m)) :
    AncestorRule N (some ev) (rootEvent T) p (root m) := by
  cases ev with
  | speciation => simpa [AncestorRule,Lower] using down
  | duplication =>
    by_cases dd : rootEvent T = some .duplication
    · simpa [AncestorRule,Lower,dd] using down
    · obtain ⟨s,child⟩ := not_dup_root valid dd
      rcases p with vertex|e
      · exact False.elim a
      · have diff : (.inr e : Location V E) ≠ root m := by rw [child]; simp
        have strict := (N.strict_iff_weak_ne).mpr ⟨down,diff⟩
        simpa [AncestorRule,dd] using strict

/-- Adjacent (R3) is recovered immediately from its full event-sensitive form. -/
theorem rule_lower (N : Network V E) {ev b p q}
    (h : AncestorRule N (some ev) b p q) : Lower N ev p q := by
  cases ev with
  | speciation => simpa [AncestorRule,Lower] using h
  | duplication => exact rule_weak N h

theorem all_ancestors (N : Network V E) {T : Gene V} {a b : Address T}
    (rel : Above a b) {m : Maps E T} (hv : Valid N T m) :
    AncestorRule N (eventAt a) (eventAt b) (atAddress m a) (atAddress m b) := by
  induction T with
  | leaf species => cases rel
  | node ev k kids ih =>
    obtain ⟨p,sub⟩ := m
    cases rel with
    | inside i lower => exact ih i lower (hv.2.1 i).1
    | through i x =>
      have one := adjacent_rule N hv.1 (hv.2.1 i).1 (hv.2.1 i).2
      rcases at_root_or_below x with rfl|below
      · exact one
      · exact rule_trans N one (ih i below (hv.2.1 i).1)

theorem route_branches_iff {I : Type*} (N : Network V E) (ev : Event) (p : Location V E)
    (kids : I → Location V E) : RouteBranches N ev p kids ↔ Branches N ev p kids := by
  cases ev <;> cases p <;> try rfl
  constructor
  · rintro ⟨i,j,a,b,l,r,ne,edgeA,edgeB,left,right,lA,rB⟩
    obtain ⟨x,y,xy,hx,hy⟩ := N.separated_iff_outlets.mp ⟨a,b,l,r,ne,edgeA,edgeB,left,right,lA,rB⟩
    exact ⟨i,j,x,y,hx,hy,xy⟩
  · rintro ⟨i,j,a,b,left,right,ne⟩
    obtain ⟨x,y,l,r,xy,edgeA,edgeB,hx,hy,lA,rB⟩ := N.separated_iff_outlets.mpr ⟨a,b,ne,left,right⟩
    exact ⟨i,j,x,y,l,r,xy,edgeA,edgeB,hx,hy,lA,rB⟩

theorem leaf_event_of_valid (N : Network V E) (T : Gene V) (m : Maps E T)
    (valid : Valid N T m) : LeafEventRules N T m := by
  induction T with
  | leaf species => exact valid
  | node ev k kids ih =>
    obtain ⟨p,m⟩ := m
    exact ⟨valid.1,fun i=>ih i (m i) (valid.2.1 i).1,(route_branches_iff ..).mpr valid.2.2⟩

theorem valid_iff_literal (N : Network V E) (T : Gene V) (m : Maps E T) :
    Valid N T m ↔ Literal N T m := by
  refine ⟨fun h=>⟨leaf_event_of_valid N T m h,fun _ _ r=>all_ancestors N r h⟩,?_⟩
  induction T with
  | leaf _ => exact fun h=>h.1
  | node ev k kids ih =>
    obtain ⟨p,m⟩ := m
    rintro ⟨rules,ancestry⟩
    refine ⟨rules.1,?_ ,(route_branches_iff ..).mp rules.2.2⟩
    intro i
    refine ⟨ih i (m i) ⟨rules.2.1 i,fun x y rr=>ancestry (.child i x) (.child i y) (.inside i rr)⟩,?_⟩
    exact rule_lower N (ancestry .here (.child i .here) (.through i .here))

end TreeNet.Gene
