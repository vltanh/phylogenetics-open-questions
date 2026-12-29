module

public import OrderedDisplays.Registry
public import OrderedDisplays.Hidden
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

open scoped Classical in
def event (P : Prop) : ℝ := if P then 1 else 0

lemma event_true {P : Prop} (h : P) : event P = 1 := by simp [event,h]

lemma event_false {P : Prop} (h : ¬P) : event P = 0 := by simp [event,h]

def observed (G : Graph X) (x : X) (p : Route X) (D : Display X) : Prop :=
  ∃ i : Key X, i.1 = x ∧ D i i 0 ∧ ∃ q, Realizes G i q ∧ p <+: q

def probe (G : Graph X) (x : X) (p : Route X) (D : Display X) : ℝ := event (observed G x p D)

lemma experiment_surjective {L : Type} {t : Hierarchy L} (ht : Valid t)
    {x : L} (hx : x ∈ labels t) : ∃ i, (experiment t).output i = x := by
  induction t with
  | leaf i =>
    simp [labels] at hx
    exact ⟨(),hx.symm⟩
  | fork p r a b ia ib =>
    rw [labels,List.mem_append] at hx
    rw [experiment]
    rcases hx with ha|hb
    · obtain ⟨u,hu⟩ := ia ht.left ha
      obtain ⟨v⟩ := (experiment_properties ht.right).1.nonempty
      exact ⟨(false,u,v),hu⟩
    · obtain ⟨v,hv⟩ := ib ht.right hb
      obtain ⟨u⟩ := (experiment_properties ht.left).1.nonempty
      exact ⟨(true,u,v),hv⟩

lemma Path.attach {G F : Graph X} {z y : Option (Node X)}
    (h : Path G y (q++p)) (hp : Path G z p) (hr : Path F z r)
    (hf : ∀ v a, (v,a) ∈ q → F v a) : Path F y (q++r) := by
  induction q generalizing y with
  | nil =>
    simp only [List.nil_append] at h ⊢
    rw [h.end_unique hp]
    exact hr
  | cons c q ih =>
    rcases c with ⟨v,a⟩
    obtain ⟨hy,_,ht⟩ := h.entry
    subst y
    exact .go (hf _ _ List.mem_cons_self)
      (ih ht (fun _ _ hv => hf _ _ (List.mem_cons_of_mem _ hv)))

lemma Path.prefix_levels {G : Graph X} {z : Option (Node X)}
    (S : Skeleton G) (h : Path G z (q++p)) (hp : Path G (some u) p) (ha : (w,a) ∈ q) :
    S.level w < S.level u := by
  induction q generalizing z with
  | nil => cases ha
  | cons c q ih =>
    rcases c with ⟨v,b⟩
    rcases List.mem_cons.mp ha with he|hq
    · cases he
      cases hp with
      | go _ _ =>
        exact h.entry.2.2.strict S h.entry.2.1
          ((List.suffix_append _ _).subset List.mem_cons_self)
    · exact ih h.entry.2.2 hq

namespace Net

lemma selected_graph (s : N.Space) : ∀ u a, N.selected s u a → N.graph u a := by
  rintro u a ⟨v,rfl,rfl⟩
  exact ⟨v,rfl,experiment_mem _ _⟩

lemma unique_selected (h : N.Sound) (s : N.Space) (hu : N.selected s u a)
    (hb : N.selected s u b) : a = b := by
  obtain ⟨v,hv,rfl⟩ := hu
  obtain ⟨v',hv',rfl⟩ := hb
  have he := h.1 (hv.trans hv'.symm)
  subst v'
  rfl

lemma graph_at (h : N.Sound) (v : V) : N.graph (N.tag v) a ↔ a ∈ labels (N.tree v) := by
  constructor
  · rintro ⟨v',he,ha⟩
    exact h.1 he ▸ ha
  · exact fun ha => ⟨v,rfl,ha⟩

lemma realize_both (h : N.Sound) (hi : Realizes N.graph i p) (hj : Realizes N.graph j q)
    (hc : Compatible p q) :
    ∃ s : N.Space, Realizes (N.selected s) i p ∧ Realizes (N.selected s) j q := by
  classical
  obtain ⟨S⟩ := h.2.2.1
  have unique : Compatible (p++q) (p++q) := by
    intro u a b ha hb
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    · exact hi.1.compatible S _ _ _ ha hb
    · exact hc _ _ _ ha hb
    · exact hc.symm _ _ _ ha hb
    · exact hj.1.compatible S _ _ _ ha hb
  have valid : ∀ u a, (u,a) ∈ p++q → N.graph u a := by
    intro u a ha
    exact (List.mem_append.mp ha).elim hi.1.mem hj.1.mem
  have choose : ∀ v, ∃ t, ∀ a : Arc X, (N.tag v,a) ∈ p++q →
      (experiment (N.tree v)).output t = a := by
    intro v
    by_cases hv : ∃ a, (N.tag v,a) ∈ p++q
    · obtain ⟨a,ha⟩ := hv
      obtain ⟨t,ht⟩ := experiment_surjective (h.2.1 v) ((graph_at h v).mp (valid _ _ ha))
      exact ⟨t,fun b hb => ht.trans (unique _ _ _ ha hb)⟩
    · obtain ⟨t⟩ := (experiment_properties (h.2.1 v)).1.nonempty
      exact ⟨t,fun a ha => (hv ⟨a,ha⟩).elim⟩
  choose s hs using choose
  have incl : ∀ u a, (u,a) ∈ p++q → N.selected s u a := by
    intro u a ha
    obtain ⟨v,rfl,_⟩ := valid _ _ ha
    exact ⟨v,rfl,hs v a ha⟩
  exact ⟨s,⟨hi.1.from_steps (fun u a ha => incl u a (List.mem_append.mpr (.inl ha))),hi.2⟩,
    ⟨hj.1.from_steps (fun u a ha => incl u a (List.mem_append.mpr (.inr ha))),hj.2⟩⟩

lemma co_iff (h : N.Sound) :
    Co N.graph d i j ↔ ∃ s, N.view s i j d := by
  constructor
  · rintro ⟨p,q,hi,hj,hd,hc⟩
    obtain ⟨s,hi',hj'⟩ := realize_both h hi hj hc
    exact ⟨s,p,q,hi',hj',hd⟩
  · rintro ⟨s,p,q,hi,hj,hd⟩
    exact ⟨p,q,⟨hi.1.mono (selected_graph s),hi.2⟩,⟨hj.1.mono (selected_graph s),hj.2⟩,
      hd,fun _ _ _ ha hb => unique_selected h s (hi.1.mem ha) (hj.1.mem hb)⟩

variable [Fintype V]

lemma selected_route (h : N.Sound) (s : N.Space) (v : V) :
    ∃ p, Path (N.selected s) (some (N.tag v)) p := by
  obtain ⟨S⟩ := h.2.2.1
  let U := ∑ v, S.level (N.tag v)
  have hle (v : V) : S.level (N.tag v) ≤ U :=
    Finset.single_le_sum (f := fun v => S.level (N.tag v)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  generalize hn : U - S.level (N.tag v) = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    let a := (experiment (N.tree v)).output (s v)
    have ha : N.selected s (N.tag v) a := ⟨v,rfl,rfl⟩
    have hg := selected_graph s _ _ ha
    obtain ⟨p,hp⟩ := S.rooted hg
    rcases e : a with ⟨_|u,d⟩
    · rw [e] at ha
      exact ⟨_,.go ha .root⟩
    · rw [e] at ha hg hp
      cases hp with
      | go hb _ =>
        obtain ⟨w,hw,_⟩ := hb
        have hlt := S.down hg
        rw [← hw] at hlt
        obtain ⟨r,hr⟩ := ih (U - S.level (N.tag w)) (by have := hle w; omega) w rfl
        rw [hw] at hr
        exact ⟨_,.go ha hr⟩

lemma observed_iff {z : Option (Node X)} (h : N.Sound) (s : N.Space)
    (hp : Path N.graph (some (.inl x)) (q++p)) (hr : Path N.graph z p) :
    observed N.graph x q (N.view s) ↔ ∀ u a, (u,a) ∈ q → N.selected s u a := by
  obtain ⟨S⟩ := h.2.2.1
  constructor
  · rintro ⟨i,_,⟨t,_,hi,_,_⟩,r,hj,hq⟩
    have he := S.separate (p := t) ⟨hi.1.mono (selected_graph s),hi.2⟩ hj
    subst r
    exact fun _ _ hm => hi.1.mem (hq.subset hm)
  · intro hf
    obtain ⟨r,hs⟩ : ∃ r, Path (N.selected s) z r := by
      cases hr with
      | root => exact ⟨[],.root⟩
      | go hv _ =>
        obtain ⟨v,rfl,_⟩ := hv
        exact selected_route h s v
    have ht := hp.attach hr hs hf
    have hi := ht.mono (selected_graph s)
    have hr' : Realizes (N.selected s) (x,length (q++r)) (q++r) := ⟨ht,rfl⟩
    exact ⟨_,rfl,⟨_,_,hr',hr',⟨_,self_suffix _,self_suffix _,(hi.positive S).le⟩⟩,
      _,⟨hi,rfl⟩,List.prefix_append _ _⟩

variable [DecidableEq V]

lemma co_mass (h : N.Sound) :
    Co N.graph d i j ↔ 0 < N.single (fun D => event (D i j d)) := by
  rw [co_iff h]
  unfold single Chain.mean
  constructor
  · rintro ⟨s,hs⟩
    have pos (s : N.Space) : 0 < N.chain.prior s :=
      Finset.prod_pos fun v _ => (experiment_properties (h.2.1 v)).1.prior_pos _
    have nn (s : N.Space) : 0 ≤ event (N.view s i j d) := by unfold event; split <;> simp
    refine Finset.sum_pos' (fun t _ => mul_nonneg (pos t).le (nn t)) ⟨s,Finset.mem_univ _,?_⟩
    dsimp only
    rw [event_true hs,mul_one]
    exact pos _
  · intro hm
    by_contra hn
    have h₀ : ∀ s, event (N.view s i j d) = 0 := fun s => event_false (fun hs => hn ⟨s,hs⟩)
    simp [h₀] at hm

theorem graph_eq [Fintype W] [DecidableEq W] (h : N.Sound) (h' : M.Sound)
    (he : ∀ f, N.single f = M.single f) : N.graph = M.graph := by
  obtain ⟨S⟩ := h.2.2.1
  obtain ⟨T⟩ := h'.2.2.1
  apply skeleton_reconstruction S T h.2.2.2 h'.2.2.2
  intro d i j
  rw [co_mass h,co_mass h',he]

end Net

end Network

end OrderedDisplays
