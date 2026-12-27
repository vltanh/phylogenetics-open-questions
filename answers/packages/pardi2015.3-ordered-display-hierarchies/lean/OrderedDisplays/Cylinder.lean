module

public import OrderedDisplays.Tensor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

lemma norm_hit_pos {L : Type} [DecidableEq L] {t : Hierarchy L} {i : L}
    (ht : Valid t) (hi : i ∈ labels t) (k : ℕ) (hk : k = 3 ∨ k = 6) :
    0 < normalizedCross t i i k := by
  induction t with
  | leaf j => simp [labels] at hi; simp [normalizedCross,joint,marginal,hi]
  | fork p r a b ia ib =>
    rw [labels,List.mem_append] at hi
    rcases hi with hi|hi
    · rw [norm_L ht hi hi]
      exact mul_pos (ht.switch.factor_pos (m := 3) ⟨1,rfl⟩ (.inl (by decide)) k hk)
        (ia ht.left hi)
    · rw [norm_R ht hi hi]
      exact mul_pos (ht.switch.flip.factor_pos (m := 3) ⟨1,rfl⟩ (.inl (by decide)) k hk)
        (ib ht.right hi)

lemma hit_pos {L : Type} [DecidableEq L] {t : Hierarchy L} {i : L}
    (ht : Valid t) (hi : i ∈ labels t) (k : ℕ) (hk : k = 3 ∨ k = 6) :
    0 < joint k i i t := by
  have h := norm_hit_pos ht hi k hk
  have ha := marginal_pos ht hi
  rwa [normalizedCross,lt_div_iff₀ (mul_pos ha ha),zero_mul] at h

def Segment (G : Graph X) (x : X) (q : Route X) (z : Option (Node X)) : Prop :=
  ∃ p, Path G z p ∧ Path G (some (.inl x)) (q++p)

lemma Segment.tail_free {G : Graph X} (S : Skeleton G) (hq : Segment G x q (some u)) :
    ∀ a, (u,a) ∉ q := by
  obtain ⟨_,hp,h⟩ := hq
  exact fun _ ha => (lt_irrefl _ (h.prefix_levels S hp ha))

lemma Segment.add {G : Graph X} (S : Skeleton G) (hq : Segment G x q (some u))
    (ha : G u a) :
    Segment G x (q++[(u,a)]) a.1 := by
  obtain ⟨p,hp,h⟩ := hq
  obtain ⟨r,hr⟩ := S.rooted ha
  refine ⟨r,hr,?_⟩
  rw [List.append_assoc,List.singleton_append]
  exact h.attach hp (.go ha hr) (fun _ _ he => h.mem ((List.prefix_append _ _).subset he))

namespace Net

def requirement (N : Net X V) (q : Route X) : N.Factor := fun v t =>
  event (∀ a, (N.tag v,a) ∈ q → (experiment (N.tree v)).output t = a)

lemma empty_requirement (N : Net X V) (v : V) (h : ∀ a, (N.tag v,a) ∉ q) :
    N.requirement q v = 1 := by
  funext t
  exact event_true fun a ha => (h a ha).elim

lemma arc_requirement [DecidableEq (Arc X)] (N : Net X V) (v : V)
    (h : ∀ b, (N.tag v,b) ∈ q ↔ b = a) :
    N.requirement q v = (experiment (N.tree v)).hit a := by
  funext t
  simp [requirement,event,h,Experiment.hit,atom,eq_comm]

lemma extend_requirement [DecidableEq (Arc X)] (N : Net X V) (v : V)
    (h : ∀ b, (N.tag v,b) ∉ q) (a : Arc X) :
    N.requirement (q++[(N.tag v,a)]) v = (experiment (N.tree v)).hit a :=
  N.arc_requirement v (fun b => by simp [h b])

lemma other_requirement (h : N.Sound) {v w : V} (hn : w ≠ v) (a : Arc X) :
    N.requirement (q++[(N.tag v,a)]) w = N.requirement q w := by
  funext t
  have hne := h.1.ne hn
  simp [requirement,hne]

variable [Fintype V] [DecidableEq V] {z : Option (Node X)}

omit [DecidableEq V] in
lemma test_tensor (h : N.Sound) (hq : Segment N.graph x q z) :
    (fun s => probe N.graph x q (N.view s)) = tensor (N.requirement q) := by
  classical
  obtain ⟨_,hp,hr⟩ := hq
  funext s
  have eq : (∀ u a, (u,a) ∈ q → N.selected s u a) ↔
      ∀ v a, (N.tag v,a) ∈ q → (experiment (N.tree v)).output (s v) = a := by
    constructor
    · intro ht v a ha
      exact unique_selected h s ⟨v,rfl,rfl⟩ (ht _ _ ha)
    · intro ht u a ha
      obtain ⟨v,rfl,_⟩ := hr.mem ((List.prefix_append _ _).subset ha)
      exact ⟨v,rfl,ht v a ha⟩
  simp only [probe,observed_iff h s hr hp,eq,tensor,requirement,event,Fintype.prod_boole]

omit [Fintype V] [DecidableEq V] in
lemma requirement_cases [DecidableEq (Arc X)] (h : N.Sound) (hq : Segment N.graph x q z)
    (v : V) :
    N.requirement q v = 1 ∨ ∃ a ∈ labels (N.tree v),
      N.requirement q v = (experiment (N.tree v)).hit a := by
  obtain ⟨S⟩ := h.2.2.1
  obtain ⟨p,_,hp⟩ := hq
  by_cases he : ∃ a, (N.tag v,a) ∈ q
  · obtain ⟨a,ha⟩ := he
    have hv := (List.prefix_append q p).subset ha
    refine .inr ⟨a,(graph_at h v).mp (hp.mem hv),N.arc_requirement v ?_⟩
    exact fun b => ⟨fun hb => hp.compatible S _ _ _ ((List.prefix_append q p).subset hb) hv,
      fun hb => hb ▸ ha⟩
  · exact .inl (N.empty_requirement v fun a ha => he ⟨a,ha⟩)

lemma single_positive (h : N.Sound) (hq : Segment N.graph x q z) :
    0 < N.single (probe N.graph x q) := by
  classical
  unfold single
  rw [test_tensor h hq,tensor_mean]
  apply Finset.prod_pos
  intro v _
  have ht := h.2.1 v
  rcases requirement_cases h hq v with he|⟨a,ha,he⟩
  · rw [he,Chain.mean_one (experiment_properties ht).1]
    exact zero_lt_one
  · rw [he,marginal_experiment ht]
    exact marginal_pos ht ha

lemma lagged_positive (h : N.Sound) (hq : Segment N.graph x q z)
    (k : ℕ) (hk : k = 3 ∨ k = 6) :
    0 < N.lagged k (probe N.graph x q) (probe N.graph x q) := by
  classical
  unfold lagged
  rw [test_tensor h hq,tensor_pair]
  apply Finset.prod_pos
  intro v _
  have ht := h.2.1 v
  rcases requirement_cases h hq v with he|⟨a,ha,he⟩
  · have hs := (experiment_properties ht).1
    rw [he,Chain.one_pair hs,Chain.mean_one hs]
    exact zero_lt_one
  · rw [he,joint_experiment ht]
    exact hit_pos ht ha k hk

lemma product_extract (f g : V → ℝ) (v : V) (a : ℝ)
    (hf : f v = a) (hg : g v = 1) (he : ∀ w, w ≠ v → f w = g w) :
    (∏ w, f w) = a * ∏ w, g w := by
  have eq (w : V) : f w = (if w = v then a else 1) * g w := by
    by_cases hw : w = v
    · simp [hw,hf,hg]
    · simp [hw,he w hw]
  simp only [eq,Finset.prod_mul_distrib,Fintype.prod_ite_eq']

lemma extract_single [DecidableEq (Arc X)] (h : N.Sound) (v : V)
    (hq : Segment N.graph x q (some (N.tag v))) (ha : a ∈ labels (N.tree v)) :
    N.single (probe N.graph x (q++[(N.tag v,a)])) =
      marginal a (N.tree v) * N.single (probe N.graph x q) := by
  obtain ⟨S⟩ := h.2.2.1
  have he := hq.tail_free S
  have ha' := hq.add S ((graph_at h v).mpr ha)
  unfold single
  rw [test_tensor h ha',test_tensor h hq,tensor_mean,tensor_mean]
  apply product_extract _ _ v
  · rw [N.extend_requirement v he,marginal_experiment (h.2.1 v)]
  · rw [N.empty_requirement v he,Chain.mean_one (experiment_properties (h.2.1 v)).1]
  · intro w hn
    rw [other_requirement h hn]

lemma extract_pair [DecidableEq (Arc X)] (h : N.Sound) (v : V)
    (hq : Segment N.graph x q (some (N.tag v)))
    (ha : a ∈ labels (N.tree v)) (hb : b ∈ labels (N.tree v)) (k : ℕ) :
    N.lagged k (probe N.graph x (q++[(N.tag v,a)])) (probe N.graph x (q++[(N.tag v,b)])) =
      joint k a b (N.tree v) * N.lagged k (probe N.graph x q) (probe N.graph x q) := by
  obtain ⟨S⟩ := h.2.2.1
  have he := hq.tail_free S
  have ha' := hq.add S ((graph_at h v).mpr ha)
  have hb' := hq.add S ((graph_at h v).mpr hb)
  unfold lagged
  rw [test_tensor h ha',test_tensor h hb',test_tensor h hq,tensor_pair,tensor_pair]
  apply product_extract _ _ v
  · rw [N.extend_requirement v he,N.extend_requirement v he,joint_experiment (h.2.1 v)]
  · have hs := (experiment_properties (h.2.1 v)).1
    rw [N.empty_requirement v he,Chain.one_pair hs,Chain.mean_one hs]
  · intro w hn
    rw [other_requirement h hn,other_requirement h hn]

end Net

end Network

end OrderedDisplays
