module

public import LevelOneTriples.SplitDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset


lemma pos_member (j : Fin 3) : j ∈ positions := by
  fin_cases j <;> simp [positions]

lemma master_member {n : ℕ} {i : ℕ} {clauses : List Clause} (hi : i < n) (p : Bool) :
    Taxon.master i p ∈ others n clauses := by
  simp only [others,booleanTaxa,List.mem_toFinset,List.mem_append]
  exact Or.inl (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hi,by cases p <;> simp⟩)

lemma occurrence_member {n : ℕ} {i : ℕ} {clauses : List Clause}
    (hi : i < (constraints n clauses).length) (p : Fin 3) :
    Taxon.occurrence i p ∈ others n clauses := by
  simp only [others,booleanTaxa,List.mem_toFinset,List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hi,
    List.mem_map.mpr ⟨p,pos_member p,rfl⟩⟩)

lemma others_type {n : ℕ} {x : Taxon} {clauses : List Clause} (hx : x ∈ others n clauses) :
    x ≠ .a ∧ x ≠ .b ∧ x ≠ .sentinel ∧ x ≠ .bottom ∧ ∀ i, x ≠ .dummy i := by
  simp only [others,booleanTaxa,List.mem_toFinset,List.mem_append,List.mem_flatMap] at hx
  rcases hx with ⟨i,_,hx⟩|⟨i,_,hx⟩
  · simp at hx
    rcases hx with rfl|rfl <;> simp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  simp

lemma reference_bound {n : ℕ} {clauses : List Clause} (h : Valid n clauses)
    {r : Constraint} (hr : r ∈ constraints n clauses) (p : Fin 3)
    {i : ℕ} {neg : Bool} (hp : r p = .«variable» i neg) : i < n := by
  simp only [constraints,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with ⟨j,hj,rfl|rfl⟩|⟨q,hq,rfl⟩
  · fin_cases p <;> simp [row] at hp <;> grind
  · fin_cases p <;> simp [row] at hp <;> grind
  have hh := h.2 _ hq
  fin_cases p <;> simp [row] at hp <;> grind

/-- `thm:hard` -/
theorem encode_equivalence (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ m, Encodes (constraints n clauses) m := by
  constructor
  · rintro ⟨g,hg⟩
    let m (i : ℕ) (neg : Bool) := if neg then !(g i) else g i
    refine ⟨m,?_⟩
    intro r hr
    simp only [constraints,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with ⟨j,_,rfl|rfl⟩|⟨q,hq,rfl⟩
    · simp [row,value,m]
    · simp [row,value,m]
    change g q.1 = g q.2.1 → g q.1 = !(g q.2.2)
    have ne := hg _ hq
    intro hxy
    have nz : g q.1 ≠ g q.2.2 := fun hz => ne ⟨hxy,hxy.symm.trans hz⟩
    revert nz
    cases g q.1 <;> cases g q.2.2 <;> decide
  · rintro ⟨m,hm⟩
    have opposite (i : ℕ) (hi : i < n) : m i false ≠ m i true := by
      intro he
      have hf (z : Bool) := hm
        (row (.«variable» i false) (.«variable» i true) (.constant z))
        (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨i,List.mem_range.mpr hi,by cases z <;> simp⟩)) he
      have h₁ : m i false = false := hf false
      have h₂ : m i false = true := hf true
      exact Bool.false_ne_true (h₁.symm.trans h₂)
    refine ⟨fun i => m i false,?_⟩
    intro q hq hh
    have ht : m q.1 false = m q.2.2 true := hm _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) hh.1
    exact opposite q.2.2 (h.2 q hq).2.2.1 ((hh.1.trans hh.2).symm.trans ht)

lemma value_at {source : List Constraint} {m : ℕ → Bool → Bool}
    {i : ℕ} (hi : i < source.length) (p : Fin 3) :
    extend m source (.occurrence i p) = value m (source[i] p) := by
  simp [extend,List.getElem?_eq_getElem hi]

lemma list_entry {source : List Constraint} {i : ℕ} (hi : i < source.length) :
    (source[i],i) ∈ source.zipIdx := by
  exact List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simp⟩

lemma tied_forbidden {source : List Constraint} {i : ℕ} (hi : i < source.length)
    (p : Fin 3) {q : Triple} (hq : q ∈ ties (.occurrence i p) (source[i] p)) :
    q ∈ booleanForbiddens source :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,list_entry hi,
    List.mem_flatMap.mpr ⟨p,pos_member p,hq⟩⟩)


lemma encode_auxiliary {n : ℕ} {clauses : List Clause} (h : Valid n clauses)
    {m : ℕ → Bool → Bool} (hm : Encodes (constraints n clauses) m) :
    Auxiliary (others n clauses) (extend m (constraints n clauses)) := by
  refine ⟨rfl,rfl,fun _ => others_type,?_⟩
  intro b
  let i := 0
  have hi : i < n := h.1
  by_cases he : m i false = b
  · exact ⟨_,master_member hi false,he⟩
  by_cases he' : m i true = b
  · exact ⟨_,master_member hi true,he'⟩
  have heq : m i false = m i true := by
    revert he he'
    cases m i false <;> cases m i true <;> cases b <;> decide
  exact False.elim (he (hm (row (.«variable» i false) (.«variable» i true) (.constant b))
    (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩)) heq))

/-- `thm:hard` -/
theorem ordered_forbiddens (G : Network) (n : ℕ) (clauses : List Clause) (h : Valid n clauses)
    (m : ℕ → Bool → Bool) (hm : Encodes (constraints n clauses) m)
    (hord : Ordered G (others n clauses) (extend m (constraints n clauses))) :
    ∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q := by
  let source := constraints n clauses
  have ha : Taxon.a ∈ truthLeaves (others n clauses) := by simp [truthLeaves]
  have hb : Taxon.b ∈ truthLeaves (others n clauses) := by simp [truthLeaves]
  have ho (i : ℕ) (hi : i < source.length) (p : Fin 3) :
      Taxon.occurrence i p ∈ truthLeaves (others n clauses) :=
    mem_union_right _ (occurrence_member hi p)
  intro q hq hdisp
  rcases List.mem_append.mp hq with hrow|htie
  · obtain ⟨i,hi,hqi⟩ := List.mem_flatMap.mp hrow
    obtain rfl := List.mem_singleton.mp hqi
    have hi' : i < source.length := List.mem_range.mp hi
    obtain ⟨he,he'⟩ := hord _ (ho i hi' 0) _ (ho i hi' 1) _ (ho i hi' 2) hdisp
    rw [value_at hi',value_at hi'] at he
    rw [value_at hi',value_at hi'] at he'
    have hbad := (he' (hm source[i] (List.getElem_mem hi') he)).2
    exact (by decide : ¬ (2:ℕ) ≤ 1) hbad
  obtain ⟨⟨r,i⟩,hi,hqi⟩ := List.mem_flatMap.mp htie
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hqi
  obtain ⟨_,hi',heq⟩ := List.mem_zipIdx hi
  simp only [Nat.zero_add] at hi'
  simp only [Nat.sub_zero] at heq
  have heq' : r = source[i] := heq
  change q ∈ ties (.occurrence i p) (r p) at hp
  rw [heq'] at hp
  have hv := value_at (source := source) (m := m) hi' p
  cases he : source[i] p with
  | «variable» j b =>
    have hj := reference_bound h (List.getElem_mem hi') p he
    have hmt : Taxon.master j b ∈ truthLeaves (others n clauses) :=
      mem_union_right _ (master_member hj b)
    rw [he] at hv
    simp [he,ties] at hp
    rcases hp with rfl|rfl
    · obtain ⟨he',hr⟩ := hord _ ha _ (ho i hi' p) _ hmt hdisp
      exact (by decide : ¬ (2:ℕ) ≤ 0) (hr (he'.trans hv)).1
    · obtain ⟨he',hr⟩ := hord _ hb _ (ho i hi' p) _ hmt hdisp
      exact (by decide : ¬ (2:ℕ) ≤ 0) (hr (he'.trans hv)).1
  | constant b =>
    rw [he] at hv
    cases b
    · simp [he,ties] at hp
      subst q
      exact (Ne.symm Bool.false_ne_true) ((hord _ hb _ (ho i hi' p) _ ha hdisp).1.trans hv)
    · simp [he,ties] at hp
      subst q
      exact Bool.false_ne_true ((hord _ ha _ (ho i hi' p) _ hb hdisp).1.trans hv)


/-- `thm:hard` -/
theorem decode_forbiddens (G : Network) (n : ℕ) (clauses : List Clause)
    (h : Valid n clauses) (c : Taxon → Bool) (hc : SplitColor G (others n clauses) c)
    (hf : ∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q) :
    Satisfiable clauses := by
  let source := constraints n clauses
  let m := fun i neg => c (.master i neg)
  have ha : Taxon.a ∈ truthLeaves (others n clauses) := by simp [truthLeaves]
  have hb : Taxon.b ∈ truthLeaves (others n clauses) := by simp [truthLeaves]
  have ho (i : ℕ) (hi : i < source.length) (p : Fin 3) :
      Taxon.occurrence i p ∈ truthLeaves (others n clauses) :=
    mem_union_right _ (occurrence_member hi p)
  have tied (i : ℕ) (hi : i < source.length) (p : Fin 3) :
      c (.occurrence i p) = value m (source[i] p) := by
    have hno (q : Triple) (hq : q ∈ ties (.occurrence i p) (source[i] p)) :=
      hf q (tied_forbidden hi p hq)
    cases he : source[i] p with
    | «variable» j neg =>
      have hj := reference_bound h (List.getElem_mem hi) p he
      have hp : Taxon.master j neg ∈ truthLeaves (others n clauses) :=
        mem_union_right _ (master_member hj neg)
      change c (.occurrence i p) = c (.master j neg)
      by_contra hn
      cases hy : c (.occurrence i p)
      · have hx := hc.1.trans hy.symm
        exact hno ⟨.a,.occurrence i p,.master j neg⟩ (by simp [he,ties])
          (hc.2.2 _ ha _ (ho i hi p) _ hp (by simp) hx (fun h' => hn (hx.symm.trans h')))
      · have hx := hc.2.1.trans hy.symm
        exact hno ⟨.b,.occurrence i p,.master j neg⟩ (by simp [he,ties])
          (hc.2.2 _ hb _ (ho i hi p) _ hp (by simp) hx (fun h' => hn (hx.symm.trans h')))
    | constant z =>
      have hn : c .a ≠ c .b := by rw [hc.1,hc.2.1]; decide
      cases z <;> cases hy : c (.occurrence i p)
      · rfl
      · exact False.elim (hno ⟨.b,.occurrence i p,.a⟩ (by simp [he,ties])
          (hc.2.2 _ hb _ (ho i hi p) _ ha (by simp) (hc.2.1.trans hy.symm) hn.symm))
      · exact False.elim (hno ⟨.a,.occurrence i p,.b⟩ (by simp [he,ties])
          (hc.2.2 _ ha _ (ho i hi p) _ hb (by simp) (hc.1.trans hy.symm) hn))
      · rfl
  apply (encode_equivalence n clauses h).mpr
  refine ⟨m,?_⟩
  intro r hr
  change r ∈ source at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  rw [← tied i hi 0,← tied i hi 1,← tied i hi 2]
  intro he
  by_contra hn
  have hdisp := hc.2.2 _ (ho i hi 0) _ (ho i hi 1) _ (ho i hi 2) (by simp) he hn
  exact hf _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_singleton.mpr rfl⟩)) hdisp

end LevelOneTriples
