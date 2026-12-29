module

public import TripartitionFibres.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

variable {n : ℕ} {N : Network n}

abbrev Network.cluster (G : Network n) (v : G.Vertex) := (G.profile v).1
abbrev Network.strictCluster (G : Network n) (v : G.Vertex) := (G.profile v).2
def Network.Visible (G : Network n) (v : G.Vertex) : Prop := (G.strictCluster v).Nonempty

theorem Network.treeChildBinary.valid (h : N.treeChildBinary) : N.Valid :=
  ⟨h.1,h.2.1⟩

theorem chain_iff (p : List N.Vertex) :
    p.IsChain (fun a b => N.arc a b = true) ↔
      ∀ e ∈ p.zip (p.drop 1), N.arc e.1 e.2 = true := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [List.isChain_cons_cons,ih]
      change _ ↔ ∀ e ∈ (a,b)::_, _
      simp only [List.mem_cons, forall_eq_or_imp]
      rfl

theorem Network.path.chain {a b : N.Vertex} {p : List N.Vertex} (h : N.path a b p) :
    p.IsChain (fun x y => N.arc x y = true) :=
  (chain_iff p).mpr h.2.2


theorem path_join {a b c : N.Vertex} {p q : List N.Vertex}
    (hp : N.path a b p) (hq : N.path b c q) :
    ∃ r, N.path a c r ∧ r.length + 1 = p.length + q.length ∧
      ∀ v, v ∈ r ↔ v ∈ p ∨ v ∈ q := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hq.1
  refine ⟨pre ++ b :: post, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [List.head?_append, List.head?_cons] using hp.1
  · rw [List.getLast?_append, hq.2.1]
    rfl
  · have hpre := List.isChain_append.mp hp.chain
    apply (chain_iff _).mp
    exact hpre.1.append hq.chain (by simpa only [List.head?_cons] using hpre.2.2)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro v
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem path_split {a v b : N.Vertex} {p : List N.Vertex}
    (hp : N.path a b p) (hv : v ∈ p) :
    ∃ pre post, p = pre ++ v :: post ∧ N.path a v (pre ++ [v]) ∧
      N.path v b (v :: post) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hv
  have hc := List.isChain_append.mp hp.chain
  refine ⟨pre, post, rfl, ⟨?_, ?_, ?_⟩, ⟨rfl, ?_, (chain_iff _).mp hc.2.1⟩⟩
  · simpa only [List.head?_append, List.head?_cons] using hp.1
  · simp
  · apply (chain_iff _).mp
    exact hc.1.append (by simp) (by simpa only [List.head?_cons] using hc.2.2)
  · cases h : (v :: post).getLast? with
    | none => simp at h
    | some b' => simpa only [List.getLast?_append, h, Option.some_or] using hp.2.1

theorem reaches_self (v : N.Vertex) : N.reaches v v :=
  ⟨[v], rfl, rfl, by simp⟩

theorem reaches_trans {u v w : N.Vertex} (hu : N.reaches u v) (hv : N.reaches v w) :
    N.reaches u w := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr, _⟩ := path_join hp hq
  exact ⟨r, hr⟩

theorem reaches_antisymm (hN : N.Valid) {u v : N.Vertex}
    (hu : N.reaches u v) (hv : N.reaches v u) : u = v := by
  by_contra hn
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr, hlen, _⟩ := path_join hp hq
  have hp' : 1 < p.length := by
    cases p with
    | nil => have he := hp.1; simp at he
    | cons a p =>
      cases p with
      | nil => exact (hn (by simpa using hp.1.symm.trans hp.2.1)).elim
      | cons b p => simp
  have hq' : 0 < q.length := by
    cases q with
    | nil => have he := hq.1; simp at he
    | cons => simp
  have := hN.2 u r hr
  omega

theorem dominates_self (v : N.Vertex) : N.dominates v v := by
  intro p hp
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  simp

theorem dominates_root (v : N.Vertex) : N.dominates N.root v := by
  intro p hp
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hp.1
  simp

theorem dominates_reaches (hN : N.Valid) {u v : N.Vertex} (hd : N.dominates u v) :
    N.reaches u v := by
  obtain ⟨p, hp⟩ := hN.1 v
  obtain ⟨_, suffix, _, _, hs⟩ := path_split hp (hd p hp)
  exact ⟨_, hs⟩

theorem dominates_trans {u v w : N.Vertex} (hu : N.dominates u v) (hv : N.dominates v w) :
    N.dominates u w := by
  intro p hp
  obtain ⟨pre, post, he, hs, _⟩ := path_split hp (hv p hp)
  rw [he]
  simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using
    Or.imp_right (fun h => Or.inl h) (List.mem_append.mp (hu _ hs))

theorem comparable_from_dominated_descendant (hN : N.Valid) {u v w : N.Vertex}
    (hu : N.reaches u w) (hv : N.dominates v w) : N.reaches u v ∨ N.reaches v u := by
  obtain ⟨p, hp⟩ := hN.1 u
  obtain ⟨q, hq⟩ := hu
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm v).mp (hv r hr) with hh | hh
  · obtain ⟨_, _, _, _, hs⟩ := path_split hp hh
    exact Or.inr ⟨_, hs⟩
  · obtain ⟨_, _, _, hs, _⟩ := path_split hq hh
    exact Or.inl ⟨_, hs⟩

theorem dominates_of_reaches_common_descendant (hN : N.Valid) {u v w : N.Vertex}
    (huv : N.reaches u v) (hvw : N.reaches v w) (huw : N.dominates u w) :
    N.dominates u v := by
  intro p hp
  obtain ⟨q, hq⟩ := hvw
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm u).mp (huw r hr) with h | h
  · exact h
  · obtain ⟨_, _, _, he, _⟩ := path_split hq h
    have eq := reaches_antisymm hN huv ⟨_, he⟩
    exact eq ▸ dominates_self v p hp



theorem mem_cluster_iff (u : N.Vertex) (i : Fin n) :
    i ∈ N.cluster u ↔ N.reaches u (N.leaf i) := by
  unfold Network.cluster
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem mem_strict_cluster_iff (u : N.Vertex) (i : Fin n) :
    i ∈ N.strictCluster u ↔ N.dominates u (N.leaf i) := by
  unfold Network.strictCluster
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem reaches_cluster_subset {u v : N.Vertex} (h : N.reaches u v) :
    N.cluster v ⊆ N.cluster u :=
  fun i hi => (mem_cluster_iff u i).mpr (reaches_trans h ((mem_cluster_iff v i).mp hi))

theorem dominates_cluster_subset {u v : N.Vertex} (h : N.dominates u v) :
    N.strictCluster v ⊆ N.strictCluster u :=
  fun i hi => (mem_strict_cluster_iff u i).mpr (dominates_trans h ((mem_strict_cluster_iff v i).mp hi))

theorem visible_comparable (hN : N.Valid) {u v : N.Vertex} (hv : N.Visible v)
    (hC : N.cluster v ⊆ N.cluster u) : N.reaches u v ∨ N.reaches v u := by
  obtain ⟨i, hi⟩ := hv
  have hd := (mem_strict_cluster_iff v i).mp hi
  have hr := (mem_cluster_iff v i).mpr (dominates_reaches hN hd)
  exact comparable_from_dominated_descendant hN ((mem_cluster_iff u i).mp (hC hr)) hd

theorem reaches_equal_cluster_dom (hN : N.Valid) {u v : N.Vertex} (hu : N.Visible u)
    (hC : N.cluster v = N.cluster u) (hr : N.reaches u v) : N.dominates u v := by
  obtain ⟨i, hi⟩ := hu
  have hd := (mem_strict_cluster_iff u i).mp hi
  have hc := (mem_cluster_iff u i).mpr (dominates_reaches hN hd)
  exact dominates_of_reaches_common_descendant hN hr ((mem_cluster_iff v i).mp (hC ▸ hc)) hd

theorem comparable_dominates (hN : N.Valid) {u v : N.Vertex} {i : Fin n}
    (hu : i ∈ N.strictCluster u) (hv : i ∈ N.strictCluster v) :
    N.dominates u v ∨ N.dominates v u := by
  have hu' := (mem_strict_cluster_iff u i).mp hu
  have hv' := (mem_strict_cluster_iff v i).mp hv
  have hru := dominates_reaches hN hu'
  have hrv := dominates_reaches hN hv'
  rcases comparable_from_dominated_descendant hN hru hv' with h | h
  · exact Or.inl (dominates_of_reaches_common_descendant hN h hrv hu')
  · exact Or.inr (dominates_of_reaches_common_descendant hN h hru hv')

theorem visible_order_formulas {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u ≠ N.profile v) :
    (N.reaches u v ↔
      N.cluster v ⊂ N.cluster u ∨
        (N.cluster v = N.cluster u ∧ N.strictCluster v ⊂ N.strictCluster u)) ∧
    (N.dominates u v ↔
      N.strictCluster v ⊂ N.strictCluster u ∨
        (N.strictCluster v = N.strictCluster u ∧ N.cluster v ⊂ N.cluster u)) := by
  constructor
  · constructor
    · intro h
      have hc := reaches_cluster_subset h
      by_cases he : N.cluster v = N.cluster u
      · refine Or.inr ⟨he, Finset.ssubset_iff_subset_ne.mpr ⟨dominates_cluster_subset
          (reaches_equal_cluster_dom hN hu he h), ?_⟩⟩
        exact fun ha => hkey (Prod.ext he.symm ha.symm)
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hc, he⟩)
    · rintro (hc | ⟨he, ha⟩)
      · rcases visible_comparable hN hv hc.subset with hr | hr
        · exact hr
        · exact (hc.not_subset (reaches_cluster_subset hr)).elim
      · rcases visible_comparable hN hv he.le with hr | hr
        · exact hr
        · exact (ha.not_subset (dominates_cluster_subset
            (reaches_equal_cluster_dom hN hv he.symm hr))).elim
  · constructor
    · intro h
      have ha := dominates_cluster_subset h
      by_cases he : N.strictCluster v = N.strictCluster u
      · refine Or.inr ⟨he, Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset (dominates_reaches hN h), ?_⟩⟩
        exact fun hc => hkey (Prod.ext hc.symm he.symm)
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨ha, he⟩)
    · obtain ⟨i, hi⟩ := hv
      rintro (ha | ⟨he, hc⟩)
      · rcases comparable_dominates hN (ha.subset hi) hi with hd | hd
        · exact hd
        · exact (ha.not_subset (dominates_cluster_subset hd)).elim
      · have hi' : i ∈ N.strictCluster u := he ▸ hi
        rcases comparable_dominates hN hi' hi with hd | hd
        · exact hd
        · exact (hc.not_subset (reaches_cluster_subset (dominates_reaches hN hd))).elim

theorem visible_class_convex_chains {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u = N.profile v) :
    (N.reaches u v ∨ N.reaches v u) ∧
    (N.reaches u v ↔ N.dominates u v) ∧
    ∀ w, N.Visible w → N.reaches u w → N.reaches w v →
      N.profile w = N.profile u := by
  have hc : N.cluster v = N.cluster u := (congrArg Prod.fst hkey).symm
  have ha : N.strictCluster v = N.strictCluster u := (congrArg Prod.snd hkey).symm
  refine ⟨visible_comparable hN hv hc.le,
    ⟨reaches_equal_cluster_dom hN hu hc, dominates_reaches hN⟩, ?_⟩
  intro w hw huw hwv
  have hc' : N.cluster w = N.cluster u :=
    Subset.antisymm (reaches_cluster_subset huw) (hc ▸ reaches_cluster_subset hwv)
  have hd := reaches_equal_cluster_dom hN hu hc' huw
  have h'd := reaches_equal_cluster_dom hN hw (hc.trans hc'.symm) hwv
  have hsub : N.strictCluster u ⊆ N.strictCluster w := by
    rw [← ha]
    exact dominates_cluster_subset h'd
  exact Prod.ext hc' (Subset.antisymm (dominates_cluster_subset hd) hsub)

theorem edge_reaches {u v : N.Vertex} (h : N.arc u v = true) : N.reaches u v :=
  ⟨[u,v],rfl,rfl,by simp [h]⟩

theorem first_edge {u v : N.Vertex} {p : List N.Vertex} (h : N.path u v p) :
    (u = v ∧ p.length = 1) ∨ ∃ a, N.arc u a = true ∧ N.reaches a v := by
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp h.1
  cases post with
  | nil => exact Or.inl ⟨Option.some.inj h.2.1, rfl⟩
  | cons a post =>
    have hc := List.isChain_cons_cons.mp h.chain
    exact Or.inr ⟨a,hc.1,a :: post,rfl,by simpa using h.2.1,(chain_iff _).mp hc.2⟩

theorem last_edge {u v : N.Vertex} {p : List N.Vertex} (h : N.path u v p) :
    (u = v ∧ p.length = 1) ∨ ∃ a q, N.arc a v = true ∧ N.path u a q ∧ p = q ++ [v] := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h.2.1
  cases he : pre.getLast? with
  | none =>
    have h0 : pre = [] := by simpa using he
    subst pre
    exact Or.inl ⟨Option.some.inj h.1.symm,rfl⟩
  | some a =>
    have hc := List.isChain_append.mp h.chain
    refine Or.inr ⟨a, pre, ?_, ⟨?_, he, (chain_iff _).mp hc.1⟩, rfl⟩
    · exact hc.2.2 a he v rfl
    · cases pre with
      | nil => simp at he
      | cons x t => exact h.1

theorem dominates_back {u v a : N.Vertex} (hu : N.dominates u v)
    (ha : N.arc a v = true) (hne : u ≠ v) : N.dominates u a := by
  intro p hp
  obtain ⟨r,hr,_,hm⟩ := path_join hp (show N.path a v [a,v] from
    ⟨rfl,rfl,by simp [ha]⟩)
  rcases (hm u).mp (hu r hr) with h | h
  · exact h
  · have he : u = a := by simpa [hne] using h
    rw [he]
    exact dominates_self _ _ hp

theorem dominates_step {u v : N.Vertex} (hne : v ≠ N.root)
    (parents : ∀ a, N.arc a v = true → N.dominates u a) : N.dominates u v := by
  intro p hp
  rcases last_edge hp with h | ⟨a,q,ha,hq,rfl⟩
  · exact (hne h.1.symm).elim
  · exact List.mem_append.mpr (Or.inl (parents a ha q hq))

theorem no_loop (hN : N.Valid) {v : N.Vertex} : N.arc v v ≠ true :=
  fun h => by have := hN.2 v [v,v] ⟨rfl,rfl,by simp [h]⟩; simp at this

end TripartitionFibresChallenge
