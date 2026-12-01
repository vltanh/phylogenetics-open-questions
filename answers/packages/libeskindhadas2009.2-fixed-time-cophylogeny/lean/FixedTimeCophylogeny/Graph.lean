import FixedTimeCophylogeny.Main
namespace FixedTimeCophylogeny

abbrev stemNode {n m : ℕ} (i : Fin (m-1)) : ParasiteNode n m := Sum.inl i
abbrev testNode {n m : ℕ} (e : Fin m) : ParasiteNode n m := Sum.inr (Sum.inl e)
abbrev mergeNode {n m : ℕ} (v : Fin n) (j : Fin 3) : ParasiteNode n m :=
  Sum.inr (Sum.inr (Sum.inl (v,j)))
abbrev tipNode {n m : ℕ} (v : Fin n) : ParasiteNode n m :=
  Sum.inr (Sum.inr (Sum.inr v))

def pTime {n m : ℕ} : ParasiteNode n m → ℕ
  | Sum.inl i => i.val+2
  | Sum.inr (Sum.inl _) => m+3
  | Sum.inr (Sum.inr (Sum.inl (_,j))) => m+5+j.val
  | Sum.inr (Sum.inr (Sum.inr _)) => m+11

def position {n m : ℕ} (A : Assignment n m) : ParasiteNode n m → HostEdge
  | Sum.inl i => A.stem i
  | Sum.inr (Sum.inl e) => A.test e
  | Sum.inr (Sum.inr (Sum.inl (v,j))) => A.merge v j
  | Sum.inr (Sum.inr (Sum.inr v)) => A.tip v

/-- Literal parasite adjacency. Incidence ports 0,1 enter merger 0,
    port 2 enters merger 1, and port 3 enters merger 2. -/
inductive PArc {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → ParasiteNode n m → Prop
  | stem_test (i : Fin (m-1)) :
      PArc I hm (stemNode i) (testNode ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩)
  | stem_next (i j : Fin (m-1)) (h : j.val = i.val+1) :
      PArc I hm (stemNode i) (stemNode j)
  | stem_last (i : Fin (m-1)) (h : i.val+1 = m-1) :
      PArc I hm (stemNode i) (testNode ⟨m-1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (Nat.zero_lt_succ 0)⟩)
  | test_side (e : Fin m) (side : Fin 2) :
      PArc I hm (testNode e) (mergeNode (endpoint I e side) (portMerge I e side))
  | merge_next (v : Fin n) (i j : Fin 3) (h : j.val = i.val+1) :
      PArc I hm (mergeNode v i) (mergeNode v j)
  | merge_tip (v : Fin n) : PArc I hm (mergeNode v ⟨2, Nat.lt_succ_self 2⟩) (tipNode v)

theorem parasite_arcs_increase {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    {u v : ParasiteNode n m} (h : PArc I hm u v) : pTime u < pTime v := by
  cases h with
  | stem_test i => have := i.isLt; simp [pTime]; omega
  | stem_next i j h => simp [pTime]; omega
  | stem_last i h => simp [pTime]; omega
  | test_side e side => simp [pTime]; omega
  | merge_next v i j h => simp [pTime]; omega
  | merge_tip v => norm_num [pTime]

theorem parasite_no_loop {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : ¬ PArc I hm v v := by
  intro h; exact (Nat.lt_irrefl _) (parasite_arcs_increase I hm h)

abbrev PReach {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :=
  Relation.ReflTransGen (PArc I hm)

def pRoot {n m : ℕ} (hm : 2 ≤ m) : ParasiteNode n m := stemNode ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm)⟩

theorem reaches_stem {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (j : ℕ) (hj : j < m-1) : PReach I hm (pRoot hm) (stemNode ⟨j,hj⟩) := by
  revert hj
  induction j with
  | zero => intro hj; exact Relation.ReflTransGen.refl
  | succ j ih =>
      intro hj
      have hp : j < m-1 := by omega
      exact (ih hp).tail (PArc.stem_next ⟨j,hp⟩ ⟨j+1,hj⟩ rfl)

theorem reaches_test {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (e : Fin m) : PReach I hm (pRoot hm) (testNode e) := by
  by_cases he : e.val < m-1
  · exact (reaches_stem I hm e.val he).tail (PArc.stem_test ⟨e.val,he⟩)
  · have hlast : e = ⟨m-1,by omega⟩ := by apply Fin.ext; simp only [Fin.val_mk]; have := e.isLt; omega
    rw [hlast]
    have hp : m-2 < m-1 := by omega
    exact (reaches_stem I hm (m-2) hp).tail
      (PArc.stem_last ⟨m-2,hp⟩ (by simp only [Fin.val_mk]; omega))

theorem incoming_port_arc {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : Fin n) (j : Fin 4) :
    PArc I hm (testNode (I.port.symm (v,j)).1) (mergeNode v (attach j)) := by
  have h := PArc.test_side (I := I) (hm := hm)
    (I.port.symm (v,j)).1 (I.port.symm (v,j)).2
  simpa only [endpoint,portMerge,Prod.eta,I.port.apply_symm_apply] using h

theorem reaches_merge {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : Fin n) (j : Fin 3) : PReach I hm (pRoot hm) (mergeNode v j) := by
  have h0 : PReach I hm (pRoot hm) (mergeNode v 0) :=
    (reaches_test I hm (I.port.symm (v,0)).1).tail (incoming_port_arc I hm v 0)
  have h1 : PReach I hm (pRoot hm) (mergeNode v 1) :=
    h0.tail (PArc.merge_next v 0 1 rfl)
  have h2 : PReach I hm (pRoot hm) (mergeNode v 2) :=
    h1.tail (PArc.merge_next v 1 2 rfl)
  fin_cases j <;> assumption

theorem root_reaches_every_node {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : PReach I hm (pRoot hm) v := by
  rcases v with i | e | ⟨v,j⟩ | v
  · exact reaches_stem I hm i.val i.isLt
  · exact reaches_test I hm e
  · exact reaches_merge I hm v j
  · exact (reaches_merge I hm v 2).tail (PArc.merge_tip v)

theorem root_has_no_parent {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : ¬ PArc I hm v (pRoot hm) := by
  intro h
  have ht := parasite_arcs_increase I hm h
  have lower : 2 ≤ pTime v := by
    rcases v with i | e | ⟨v,j⟩ | v <;> simp only [pTime] <;> omega
  have rootTime : pTime (pRoot (n := n) hm) = 2 := rfl
  omega

/-- Every arc of a feasible source map is a no-switch arc. This is a
    conclusion of the synchronized construction, not an extra assumption. -/
theorem feasible_all_arcs_stay {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (hA : feasible I hm A)
    {u v : ParasiteNode n m} (h : PArc I hm u v) :
    stays (position A u) (position A v) := by
  have ha := (timed_iff_allowed hm A).1 hA.1
  cases h with
  | stem_test i => simpa [position,ha.1 i] using stem_stays (A.test _)
  | stem_next i j h => simpa [position,ha.1 i] using stem_stays (A.stem j)
  | stem_last i h => simpa [position,ha.1 i] using stem_stays (A.test _)
  | test_side e side =>
      obtain ⟨k,hk⟩ := ha.2.1 e
      obtain ⟨c,hc⟩ := ha.2.2.1 (endpoint I e side) (portMerge I e side)
      have hf := hA.2.2.1 e
      obtain ⟨a,ha0⟩ := ha.2.2.1 (endpoint I e 0) (portMerge I e 0)
      obtain ⟨b,hb0⟩ := ha.2.2.1 (endpoint I e 1) (portMerge I e 1)
      rw [hk,ha0,hb0] at hf
      have hg : ∀ k a b : Color, fork (pairEdge k) (colorEdge a) (colorEdge b) →
          stays (pairEdge k) (colorEdge a) ∧ stays (pairEdge k) (colorEdge b) := by
        unfold fork stays through reaches
        decide
      have hs := hg k a b hf
      fin_cases side
      · simpa [position,hk,ha0] using hs.1
      · simpa [position,hk,hb0] using hs.2
  | merge_next v i j hij =>
      simp only [position,merger_constant hA]
      exact (color_stays_iff _ _).2 rfl
  | merge_tip v =>
      simpa [position,merger_constant hA,ha.2.2.2 v] using color_tip (decode A v)


def parentTest {n m : ℕ} (I : Incidence n m) (v : Fin n) (j : Fin 4) :
    ParasiteNode n m := testNode (I.port.symm (v,j)).1

def pParents {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → List (ParasiteNode n m)
  | Sum.inl i => if h : i.val = 0 then []
      else [stemNode ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩]
  | Sum.inr (Sum.inl e) => if h : e.val < m-1 then [stemNode ⟨e.val,h⟩]
      else [stemNode ⟨m-2, Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm) (Nat.lt_succ_self 1)⟩]
  | Sum.inr (Sum.inr (Sum.inl (v,j))) =>
      ![[parentTest I v ⟨0, Nat.zero_lt_succ 3⟩,parentTest I v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩],
        [mergeNode v ⟨0, Nat.zero_lt_succ 2⟩,parentTest I v ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩],
        [mergeNode v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,parentTest I v ⟨3, Nat.lt_succ_self 3⟩]] j
  | Sum.inr (Sum.inr (Sum.inr v)) => [mergeNode v ⟨2, Nat.lt_succ_self 2⟩]

theorem parents_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ x ∈ pParents I hm y := by
  constructor
  · intro h
    cases h with
    | stem_test i => simp [pParents,i.isLt]
    | stem_next i j h =>
        have hj : j.val ≠ 0 := by omega
        simp only [pParents,dif_neg hj,List.mem_singleton]
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
    | stem_last i h =>
        simp only [pParents, lt_self_iff_false, dite_false, List.mem_singleton]
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
    | test_side e side =>
        generalize hq : I.port (e,side) = q
        have hs : I.port.symm q = (e,side) := by
          rw [←hq]; exact I.port.symm_apply_apply _
        rcases q with ⟨v,j⟩
        simp only [endpoint,portMerge,hq]
        have hparent : parentTest I v j = testNode e :=
          congrArg (fun pair : Fin m × Fin 2 => testNode pair.1) hs
        fin_cases j
        · simp only [pParents, attach]
          apply List.mem_cons.mpr
          exact Or.inl hparent.symm
        · simp only [pParents, attach]
          apply List.mem_cons.mpr
          exact Or.inr (List.mem_singleton.mpr hparent.symm)
        · simp only [pParents, attach]
          apply List.mem_cons.mpr
          exact Or.inr (List.mem_singleton.mpr hparent.symm)
        · simp only [pParents, attach]
          apply List.mem_cons.mpr
          exact Or.inr (List.mem_singleton.mpr hparent.symm)
    | merge_next v i j h =>
        fin_cases i <;> fin_cases j <;> simp_all [pParents]
    | merge_tip v => simp [pParents]
  · intro h
    rcases y with i | e | ⟨v,j⟩ | v
    · by_cases hi : i.val = 0
      · simp [pParents,hi] at h
      · simp only [pParents,dif_neg hi,List.mem_singleton] at h
        subst x
        exact PArc.stem_next _ i (by simp only [Fin.val_mk]; have := i.isLt; omega)
    · by_cases he : e.val < m-1
      · simp only [pParents,dif_pos he,List.mem_singleton] at h
        subst x
        exact PArc.stem_test ⟨e.val,he⟩
      · simp only [pParents,dif_neg he,List.mem_singleton] at h
        subst x
        have hl : e = ⟨m-1,by omega⟩ := by apply Fin.ext; simp only [Fin.val_mk]; have := e.isLt; omega
        rw [hl]
        exact PArc.stem_last ⟨m-2,by omega⟩ (by simp only [Fin.val_mk]; omega)
    · fin_cases j
      · simp [pParents] at h
        rcases h with h | h
        · subst x; exact incoming_port_arc I hm v 0
        · subst x; exact incoming_port_arc I hm v 1
      · simp [pParents] at h
        rcases h with h | h
        · subst x; exact PArc.merge_next v 0 1 rfl
        · subst x; exact incoming_port_arc I hm v 2
      · simp [pParents] at h
        rcases h with h | h
        · subst x; exact PArc.merge_next v 1 2 rfl
        · subst x; exact incoming_port_arc I hm v 3
    · simp only [pParents,List.mem_singleton] at h
      subst x
      exact PArc.merge_tip v

theorem distinct_incident_tests {n m : ℕ} (I : Incidence n m)
    (v : Fin n) (j k : Fin 4) (hjk : j ≠ k) : parentTest I v j ≠ parentTest I v k := by
  intro he
  have hfst : (I.port.symm (v,j)).1 = (I.port.symm (v,k)).1 := by
    simpa [parentTest,testNode] using he
  rcases ha : I.port.symm (v,j) with ⟨ea,sa⟩
  rcases hb : I.port.symm (v,k) with ⟨eb,sb⟩
  have hpa : I.port (ea,sa) = (v,j) := by rw [←ha]; exact I.port.apply_symm_apply _
  have hpb : I.port (eb,sb) = (v,k) := by rw [←hb]; exact I.port.apply_symm_apply _
  rw [ha,hb] at hfst
  simp only at hfst
  subst eb
  have hnl := I.noLoop ea
  fin_cases sa <;> fin_cases sb
  · have hx := hpa.symm.trans hpb; exact hjk (congrArg Prod.snd hx)
  · exact hnl ((congrArg Prod.fst hpa).trans (congrArg Prod.fst hpb).symm)
  · exact hnl ((congrArg Prod.fst hpb).trans (congrArg Prod.fst hpa).symm)
  · have hx := hpa.symm.trans hpb; exact hjk (congrArg Prod.snd hx)

theorem parents_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pParents I hm v).Nodup := by
  rcases v with i | e | ⟨v,j⟩ | v
  · dsimp [pParents]; split_ifs <;> simp
  · dsimp [pParents]; split_ifs <;> simp
  · fin_cases j
    · simpa [pParents] using distinct_incident_tests I v 0 1 (by decide)
    · simp [pParents,parentTest,mergeNode,testNode]
    · simp [pParents,parentTest,mergeNode,testNode]
  · simp [pParents]

def pChildren {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → List (ParasiteNode n m)
  | Sum.inl i => [testNode ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩,
      if h : i.val+1 < m-1 then stemNode ⟨i.val+1,h⟩
        else testNode ⟨m-1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (Nat.zero_lt_succ 0)⟩]
  | Sum.inr (Sum.inl e) =>
      [mergeNode (endpoint I e ⟨0, Nat.zero_lt_succ 1⟩) (portMerge I e ⟨0, Nat.zero_lt_succ 1⟩),
       mergeNode (endpoint I e ⟨1, Nat.lt_succ_self 1⟩) (portMerge I e ⟨1, Nat.lt_succ_self 1⟩)]
  | Sum.inr (Sum.inr (Sum.inl (v,j))) =>
      ![[mergeNode v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩],[mergeNode v ⟨2, Nat.lt_succ_self 2⟩],[tipNode v]] j
  | Sum.inr (Sum.inr (Sum.inr _)) => []

theorem children_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ y ∈ pChildren I hm x := by
  constructor
  · intro h
    cases h with
    | stem_test i => simp [pChildren]
    | stem_next i j h =>
        have hi : i.val+1 < m-1 := by have := j.isLt; omega
        have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; exact h
        simp [pChildren,hi,hj]
    | stem_last i h =>
        have hi : ¬i.val+1 < m-1 := by omega
        simp [pChildren,hi]
    | test_side e side => fin_cases side <;> simp [pChildren]
    | merge_next v i j h =>
        fin_cases i <;> fin_cases j <;> simp_all [pChildren]
    | merge_tip v => simp [pChildren]
  · intro h
    rcases x with i | e | ⟨v,j⟩ | v
    · simp only [pChildren,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · subst y; exact PArc.stem_test i
      · by_cases hi : i.val+1 < m-1
        · rw [dif_pos hi] at h; subst y; exact PArc.stem_next i _ rfl
        · rw [dif_neg hi] at h; subst y
          exact PArc.stem_last i (by have := i.isLt; omega)
    · simp only [pChildren,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · subst y; exact PArc.test_side e 0
      · subst y; exact PArc.test_side e 1
    · fin_cases j
      · simp [pChildren] at h; subst y; exact PArc.merge_next v 0 1 rfl
      · simp [pChildren] at h; subst y; exact PArc.merge_next v 1 2 rfl
      · simp [pChildren] at h; subst y; exact PArc.merge_tip v
    · simp [pChildren] at h

theorem children_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pChildren I hm v).Nodup := by
  rcases v with i | e | ⟨v,j⟩ | v
  · dsimp [pChildren]
    split_ifs with hi
    · simp
    · have hn : i.val ≠ m-1 := by have := i.isLt; omega
      simp [Fin.ext_iff,hn]
  · simpa [pChildren,mergeNode] using test_children_distinct I e
  · fin_cases j <;> simp [pChildren]
  · simp [pChildren]

/-- These are actual in/out-degrees, by parents_spec, children_spec and
    the two no-duplicate lemmas. -/
theorem parasite_binary_degrees {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) :
    (v = pRoot hm ∧ (pParents I hm v).length = 0 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 2 ∧ (pChildren I hm v).length = 1) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 0) := by
  rcases v with i | e | ⟨v,j⟩ | v
  · by_cases hi : i.val = 0
    · have hz : i = ⟨0,by omega⟩ := by apply Fin.ext; exact hi
      rw [hz]
      simp [pParents,pChildren,pRoot]
    · simp [pParents,pChildren,hi]
  · dsimp [pParents,pChildren]; split_ifs <;> simp
  · fin_cases j <;> simp [pParents,pChildren]
  · simp [pParents,pChildren]

/-- Cardinality of the actual predecessor subtype, obtained from the exact
    adjacency enumeration and its no-duplicate proof. -/
theorem parasite_indegree_eq_parent_length {n m : ℕ} (I : Incidence n m)
    (hm : 2 ≤ m) (v : ParasiteNode n m) :
    Nat.card {u : ParasiteNode n m // PArc I hm u v} = (pParents I hm v).length := by
  classical
  calc
    Nat.card {u : ParasiteNode n m // PArc I hm u v} =
        Fintype.card {u : ParasiteNode n m // PArc I hm u v} :=
      Nat.card_eq_fintype_card
    _ = (pParents I hm v).toFinset.card :=
      Fintype.card_of_subtype _ (fun u => by
        simpa only [List.mem_toFinset] using (parents_spec I hm u v).symm)
    _ = (pParents I hm v).length :=
      List.toFinset_card_of_nodup (parents_nodup I hm v)

/-- There are exactly 3n actual vertices of indegree two. The predicate is
    stated using PArc itself, rather than the constructor tags of the node type. -/
theorem parasite_reticulation_count {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nat.card {v : ParasiteNode n m //
      Nat.card {u : ParasiteNode n m // PArc I hm u v} = 2} = 3*n := by
  classical
  have hmrg (v : Fin n) (j : Fin 3) :
      Nat.card {u : ParasiteNode n m // PArc I hm u (mergeNode v j)} = 2 := by
    rw [parasite_indegree_eq_parent_length]
    fin_cases j <;> rfl
  let f : (Fin n × Fin 3) → {v : ParasiteNode n m //
      Nat.card {u : ParasiteNode n m // PArc I hm u v} = 2} :=
    fun p => ⟨mergeNode p.1 p.2, hmrg p.1 p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      change mergeNode a.1 a.2 = mergeNode b.1 b.2 at h
      simpa only [mergeNode, Sum.inr.injEq, Sum.inl.injEq, Prod.eta] using h
    · rintro ⟨v,hv⟩
      rw [parasite_indegree_eq_parent_length] at hv
      rcases v with i | e | ⟨v,j⟩ | v
      · dsimp [pParents] at hv
        split_ifs at hv <;> simp at hv
      · dsimp [pParents] at hv
        split_ifs at hv <;> simp at hv
      · refine ⟨(v,j), ?_⟩
        apply Subtype.ext
        rfl
      · simp [pParents] at hv
  calc
    Nat.card {v : ParasiteNode n m //
        Nat.card {u : ParasiteNode n m // PArc I hm u v} = 2} =
        Nat.card (Fin n × Fin 3) := (Nat.card_congr (Equiv.ofBijective f hf)).symm
    _ = 3*n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega

end FixedTimeCophylogeny
