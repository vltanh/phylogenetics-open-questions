module

public import FixedTreeParsimony.Pendant
public import FixedTreeParsimony.Toggle

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Budget

def branches (T : Tree) := (treeArcs T).image Prod.fst

theorem arcs_count (T : Tree) :
    (treeArcs T).card + 2 = 2 * (leafLabels T).length := by
  induction T with
  | leaf x => simp [leafLabels]
  | fork l r il ir =>
    have h := fork_sum l r (fun _ => 1)
    simp at h
    rw [h,leafLabels,List.length_append]
    omega

theorem branches_count (T : Tree) : (branches T).card ≤ (leafLabels T).length - 1 := by
  let f := fun p : Address × Bool => (p.1,p.1 ++ [p.2])
  have h : (branches T ×ˢ (univ : Finset Bool)).card ≤ (treeArcs T).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨u,b⟩ hp
      obtain ⟨he,_⟩ := mem_product.mp hp
      change u ∈ (treeArcs T).image Prod.fst at he
      obtain ⟨e,hx,rfl⟩ := mem_image.mp he
      obtain ⟨h1,h2,c,hc⟩ := edge_spec hx
      rw [hc] at h2
      have hx : e.1 ++ [b] ∈ addresses T := by
        rcases show b = c ∨ b = !c by cases b <;> cases c <;> simp with rfl|rfl
        · exact h2
        · exact sibling h2
      simp [treeArcs,f,h1,hx]
    · rintro ⟨u,b⟩ _ ⟨v,c⟩ _ he
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨rfl,h⟩ := he
      simp at h
      rw [h]
  rw [card_product,card_univ,Fintype.card_bool] at h
  have hh := arcs_count T
  omega

variable {g : Augmentation} {T : Tree} {B : ℕ}

theorem deg_two (hg : g.valid T B) {v : Vertex} (h : inDegree g.vertical v = 1) :
    inDegree g.arcs v = 2 ↔ ∃ f ∈ g.transfers, f.2 = v := by
  rw [inDegree,Augmentation.arcs,filter_union,
    card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hg.2.2.1)]
  unfold inDegree at h
  rw [h]
  constructor
  · intro he
    have hc : (g.transfers.filter (fun e => e.2 = v)).card = 1 := by omega
    exact prev hc
  · rintro ⟨f,hf,h⟩
    have h1 : (g.transfers.filter (fun e => e.2 = v)).card = 1 := by
      refine card_eq_one.mpr ⟨f,?_⟩
      ext e
      rw [mem_filter,mem_singleton]
      exact ⟨fun he => matching hg he.1 hf (he.2.trans h.symm),
        by rintro rfl; exact ⟨hf,h⟩⟩
    rw [h1]

def Coeval (g : Augmentation) (τ : Vertex → ℕ) : Prop :=
  ∀ e ∈ g.arcs, if inDegree g.arcs e.2 = 2 then τ e.1 = τ e.2 else τ e.1 < τ e.2

variable {τ : Vertex → ℕ}

theorem co_recv (hg : g.valid T B) (hc : Coeval g τ)
    {e : Arc} (he : e ∈ g.transfers) : τ e.1 = τ e.2 := by
  have h2 := (hg.2.2.2.1 _ he).2.2.2.2.1
  have h := hc e (mem_union_right _ he)
  rwa [ite_eq_left ((deg_two hg h2).mpr ⟨e,he,rfl⟩)] at h

theorem co_donor (hg : g.valid T B) (hc : Coeval g τ)
    {e : Arc} (he : e ∈ g.transfers) {u} (hu : (u,e.1) ∈ g.vertical) : τ u < τ e.1 := by
  have h1 := (hg.2.2.2.1 _ he).2.2.1
  have hd : inDegree g.arcs e.1 ≠ 2 := by
    intro hm
    obtain ⟨f,hf,h⟩ := (deg_two hg h1).mp hm
    by_cases h' : e = f
    · subst f
      obtain ⟨r,hr⟩ := hg.2.2.2.2.1
      exact (Nat.ne_of_lt (hr _ (mem_union_right _ he))) (congrArg r h.symm)
    · exact ((hg.2.2.2.1 _ he).2.2.2.2.2.2 _ hf h').2.1 h.symm
  have h := hc (u,e.1) (mem_union_left _ hu)
  rw [ite_eq_right hd] at h
  exact h

theorem ordered_line {x : Vertex} {w : List Vertex}
    (h : ∀ e ∈ line x w, τ e.1 ≤ τ e.2) {z : Vertex} (hz : z ∈ x :: w) :
    τ x ≤ τ z := by
  induction w generalizing x with
  | nil => simp at hz; rw [hz]
  | cons y w ih =>
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_rfl
    · exact (h (x,y) (by simp)).trans (ih (fun e he => h _ (by simp [he])) hz)

theorem no_twins {x : Vertex} {w : List Vertex}
    (h : ∀ e ∈ line x w, τ e.1 ≤ τ e.2)
    {e f : Arc} (he : e ∈ line x w) (hf : f ∈ line x w)
    (hs : τ e.1 < τ e.2) (ht : τ f.1 < τ f.2) (hh : τ e.2 = τ f.2) : e = f := by
  induction w generalizing x with
  | nil => simp at he
  | cons y w ih =>
    have h' : ∀ e ∈ line y w, τ e.1 ≤ τ e.2 := fun e he => h _ (by simp [he])
    rw [line_cons,mem_insert] at he hf
    rcases he with rfl|he <;> rcases hf with rfl|hf
    · rfl
    · exact ((Nat.not_lt_of_ge (ordered_line h' (line_nodes hf).1)) (hh.symm ▸ ht)).elim
    · exact ((Nat.not_lt_of_ge (ordered_line h' (line_nodes he).1)) (hh ▸ hs)).elim
    · exact ih h' he hf

theorem layer_anchor (hg : g.valid T B) (hr : g.reduced)
    (s : Wiring T g.vertices g.vertical g.root g.labels)
    (hc : Coeval g τ) {e : Arc} (he : e ∈ g.transfers) :
    ∃ u ∈ branches T, τ e.1 = τ (s.atV u) := by
  obtain ⟨strict,hv,hh⟩ := hg.2.2.2.2.2.1
  let I := g.transfers.filter (fun f => τ f.1 = τ e.1)
  have hne : I.Nonempty := ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image I (fun f => strict f.2) hne
  obtain ⟨hf',hte⟩ := mem_filter.mp hf
  have h2 := (hg.2.2.2.1 _ hf').2.2.2.2.1
  obtain ⟨d,hd,hdf⟩ := prev h2
  have ht : τ d.1 = τ e.1 := by
    have ha := hc d (mem_union_left _ hd)
    rw [hdf,ite_eq_left ((deg_two hg h2).mpr ⟨_,hf',rfl⟩)] at ha
    exact ha.trans ((co_recv hg hc hf').symm.trans hte)
  have hm : ∀ c ∈ g.transfers, d.1 ≠ c.1 ∧ d.1 ≠ c.2 := by
    intro c hc'
    have hless := hv _ hd
    rw [hdf] at hless
    constructor
    · intro heq
      have hci : c ∈ I := mem_filter.mpr ⟨hc',by rw [←heq,ht]⟩
      exact (Nat.not_le_of_lt hless) ((hmin _ hci).trans_eq ((hh _ hc').symm.trans
        (congrArg strict heq.symm)))
    · intro heq
      have hci : c ∈ I := mem_filter.mpr ⟨hc',by rw [co_recv hg hc hc',←heq,ht]⟩
      exact (Nat.not_le_of_lt hless) ((hmin _ hci).trans_eq (congrArg strict heq.symm))
  obtain ⟨a,ha,hu⟩ := (s.arcs _).mp hd
  rcases List.mem_cons.mp (line_source hu) with hu|hu
  · exact ⟨_,mem_image_of_mem _ ha,by rw [←hu,ht]⟩
  obtain ⟨hv,_,h1,h2⟩ := s.mid_degree ha hu
  obtain ⟨c,hc',h⟩ := hr _ hv h1 h2
  exact (h.elim (hm c hc').1 (hm c hc').2).elim

def resident (s : Wiring T g.vertices g.vertical g.root g.labels) (e : Arc) (u : Edge) :=
  ∃ v, (v,e.1) ∈ s.run u

theorem locate (hg : g.valid T B) (s : Wiring T g.vertices g.vertical g.root g.labels)
    {e : Arc} (he : e ∈ g.transfers) : ∃ u ∈ treeArcs T, resident s e u := by
  obtain ⟨d,hd,h⟩ := prev (hg.2.2.2.1 _ he).2.2.1
  obtain ⟨u,hu,hv⟩ := (s.arcs _).mp hd
  exact ⟨_,hu,d.1,by rw [←h];exact hv⟩

theorem sharing (hg : g.valid T B) (s : Wiring T g.vertices g.vertical g.root g.labels)
    (hc : Coeval g τ) {e f : Arc} (he : e ∈ g.transfers) (hf : f ∈ g.transfers)
    {u : Edge} (hu : u ∈ treeArcs T) (h1 : resident s e u) (h2 : resident s f u)
    (ht : τ e.1 = τ f.1) : e = f := by
  have sub : s.run u ⊆ g.vertical := fun d hd => (s.arcs _).mpr ⟨_,hu,hd⟩
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  have hle (d) (hd : d ∈ s.run u) : τ d.1 ≤ τ d.2 := by
    have h := hc _ (mem_union_left _ (sub hd))
    split at h <;> omega
  have heq := no_twins hle hx hy (co_donor hg hc he (sub hx)) (co_donor hg hc hf (sub hy)) ht
  by_contra hn
  exact ((hg.2.2.2.1 _ he).2.2.2.2.2.2 _ hf hn).1 (congrArg Prod.snd heq)

theorem quadratic (hg : g.valid T B) (hr : g.reduced) :
    g.transfers.card ≤ ((leafLabels T).length - 1) * (2 * ((leafLabels T).length - 1)) := by
  obtain ⟨s⟩ := hg.1.wiring
  obtain ⟨τ,hτ⟩ := hg.2.2.2.2.2.2
  have pick (e : Arc) : ∃ p : Address × Edge, e ∈ g.transfers →
      p.1 ∈ branches T ∧ p.2 ∈ treeArcs T ∧ τ e.1 = τ (s.atV p.1) ∧ resident s e p.2 := by
    by_cases he : e ∈ g.transfers
    · obtain ⟨x,hx,ht⟩ := layer_anchor hg hr s hτ he
      obtain ⟨u,hu,hr⟩ := locate hg s he
      exact ⟨(x,u),fun _ => ⟨hx,hu,ht,hr⟩⟩
    exact ⟨([],[],[]),fun h => (he h).elim⟩
  choose p hp using pick
  have h : g.transfers.card ≤ (branches T ×ˢ treeArcs T).card := by
    apply card_le_card_of_injOn p
    · exact fun _ he => mem_product.mpr ⟨(hp _ he).1,(hp _ he).2.1⟩
    · intro e he f hf heq
      have hh := hp f hf
      rw [←heq] at hh
      exact sharing hg s hτ he hf hh.2.1 (hp _ he).2.2.2 hh.2.2.2
        ((hp _ he).2.2.1.trans hh.2.2.1.symm)
  rw [card_product] at h
  have he := arcs_count T
  exact h.trans (Nat.mul_le_mul (branches_count _) (by omega))

end Budget

end
end FixedTreeParsimony
