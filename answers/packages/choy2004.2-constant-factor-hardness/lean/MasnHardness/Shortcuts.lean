module

public import MasnHardness.Restriction
public import MasnHardness.Code

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α}
variable {S D : Finset V} {K : Finset α}

lemma Link.strict (h : Link N S u v) : Strict N u v := by
  induction h with
  | edge e => exact .single e
  | join _ _ _ ih it => exact ih.trans it

lemma Link.first (h : Link N S u v) :
    ∃ y, Edge N u y ∧ (y = v ∨ (y ∉ S ∧ Link N S y v)) := by
  induction h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | join m _ g ih _ =>
    obtain ⟨y,e,rfl|⟨n,t⟩⟩ := ih
    · exact ⟨_,e,Or.inr ⟨m,g⟩⟩
    · exact ⟨_,e,Or.inr ⟨n,.join m t g⟩⟩

lemma Link.last (h : Link N S u v) :
    ∃ y, Edge N y v ∧ (y = u ∨ (y ∉ S ∧ Link N S u y)) := by
  induction h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | join m g _ _ it =>
    obtain ⟨y,e,rfl|⟨n,t⟩⟩ := it
    · exact ⟨_,e,Or.inr ⟨m,g⟩⟩
    · exact ⟨_,e,Or.inr ⟨n,.join m g t⟩⟩

lemma Link.rise (v : V → ℕ) {x y : V} (h : Link N S x y)
    (p : ∀ a b, Edge N a b → v b ≤ v a + 1 ∧ (v a < v b → b ∈ S)) :
    v y ≤ v x + 1 ∧ (v x < v y → y ∈ S) := by
  induction h with
  | edge e => exact p _ _ e
  | join n _ _ ih it =>
    have k := not_lt.mp (fun g => n (ih.2 g))
    exact ⟨by omega,fun g => it.2 (by omega)⟩

lemma live_parent (g : Reach N u v) (h : v ∈ live N K) : u ∈ live N K := by
  obtain ⟨m,x,a,n,k,r⟩ := mem_filter.mp h
  have hu : u ∈ N.vertices := by
    rcases g.cases_head with rfl|⟨y,e,_⟩
    · exact m
    · exact edge_src e
  exact mem_filter.mpr ⟨hu,x,a,n,k,g.trans r⟩

lemma selected (h : N.label u = some a) (m : a ∈ K) :
    u ∈ live N K := mem_filter.mpr ⟨lab_mem h,u,a,m,h,.refl⟩

lemma Pruned.live (h : Pruned N K S) : S ⊆ MasnHardnessChallenge.live N K := by
  induction h with
  | start => exact Subset.rfl
  | step _ _ ih => exact (erase_subset _ _).trans ih

lemma Pruned.normal {S : Finset V} (h : Pruned N K S) : ∃ D, Normalized N K D := by
  by_cases k : ∀ x, ¬Contractible N S x
  · exact ⟨_,h,k⟩
  push Not at k
  obtain ⟨x,c⟩ := k
  exact Pruned.normal (.step h c)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem c.1

lemma get_normal (N : Network V α) (K : Finset α) : ∃ D, Normalized N K D :=
  (Pruned.start (N:=N) (K:=K)).normal

def safe (N : Network V α) (D : Finset V) (x : V) :=
  (∃ a, N.label x = some a) ∨
  (∃ u ∈ D, ∃ v ∈ D, Edge N x u ∧ Edge N x v ∧ u ≠ v) ∨
  (∃ u ∈ D, ∃ v ∈ D, Edge N u x ∧ Edge N v x ∧ u ≠ v)

lemma safe.stays (h : safe N D u) (g : D ⊆ S) : ¬Contractible N S u := by
  rintro ⟨_,⟨v,_,h'⟩,f,j⟩
  rcases h with ⟨a,m⟩ | ⟨x,hx,y,hy,e,k,n⟩ | ⟨x,hx,y,hy,e,k,n⟩
  · obtain ⟨w,e,_⟩ := h'.first
    rw [edge_unmarked e] at m
    contradiction
  · exact n (f _ (g hx) _ (g hy) (.edge e) (.edge k))
  · exact n (j _ (g hx) _ (g hy) (.edge e) (.edge k))

lemma survive (h : Pruned N K S) (m : D ⊆ live N K) (f : ∀ x ∈ D, safe N D x) : D ⊆ S := by
  induction h with
  | start => exact m
  | step _ c ih =>
    intro x hx
    refine mem_erase.mpr ⟨?_,ih hx⟩
    rintro rfl
    exact (f x hx).stays ih c

lemma keep (h : Pruned N K S) (k : N.label u = some a) (m : a ∈ K) : u ∈ S :=
  survive h (singleton_subset_iff.mpr (selected k m))
    (fun _ hx => (mem_singleton.mp hx).symm ▸ Or.inl ⟨_,k⟩) (mem_singleton_self _)

lemma included.numbered {T : Network W α} (h : included N S T) :
    included N S (number T id Function.injective_id) := by
  obtain ⟨f,m,i,g,k⟩ := h
  refine ⟨f ∘ decode T,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,v,rfl⟩ := mem_image.mp hx
    simpa only [Function.comp_apply,decode_code v] using m u v
  · intro x hx y hy e
    obtain ⟨u,v,rfl⟩ := mem_image.mp hx
    obtain ⟨w,z,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply,decode_code v,decode_code z] at e
    exact congrArg _ (i v z e)
  · intro x a e
    change mark T id x = some a at e
    simp [mark,mark_in e] at e
    exact g _ _ e
  · intro x y e
    exact k _ _ (edge_decode e)

def Pred (N : Network V α) (S : Finset V) (u v : V) :=
  Link N S u v ∧ ∀ x ∈ S, Link N S x v → x = u

def NextUnique (N : Network V α) (S : Finset V) (v : V) :=
  ∃ y ∈ S, Link N S v y ∧ ∀ z ∈ S, Link N S v z → z = y

inductive Tunnel (N : Network V α) (K : Finset α) (endpt : V) : V → V → Prop
  | here (x : V) : Tunnel N K endpt x endpt
  | step {x y z : V} :
    (∀ v, Edge N v y → v = x) → Edge N y z →
    (∀ v ∈ live N K, Edge N y v → v = z) →
    Tunnel N K endpt y z → Tunnel N K endpt x y

lemma next_unique (s : Pruned N K S)
    (h : Edge N u v) (one : ∀ z ∈ live N K, Edge N u z → z = v)
    (known : v ∉ S → NextUnique N S v) : NextUnique N S u := by
  have go : ∀ y ∈ S, Link N S u y → v = y ∨ (v ∉ S ∧ Link N S v y) := by
    intro y hy p
    obtain ⟨z,e,k⟩ := p.first
    have z' : z ∈ live N K := by
      rcases k with rfl|⟨_,k⟩
      · exact s.live hy
      · exact live_parent k.strict.to_reflTransGen (s.live hy)
    exact one _ z' e ▸ k
  by_cases b : v ∈ S
  · refine ⟨v,b,.edge h,?_⟩
    intro y hy p
    exact ((go y hy p).resolve_right (fun g => g.1 b)).symm
  obtain ⟨y,m,p,f⟩ := known b
  refine ⟨y,m,.join b (.edge h) p,?_⟩
  intro z hz g
  exact f z hz ((go z hz g).resolve_left (fun e => b (e.symm ▸ hz))).2

lemma Tunnel.next (s : Pruned N K S) (endp : w ∈ S) (h : Tunnel N K w u v)
    (n : v ∉ S) : NextUnique N S v := by
  induction h with
  | here => contradiction
  | step _ e f _ ih => exact next_unique s e f ih

lemma Tunnel.direct {a' : V} (s : Normalized N K S) (endp : w ∈ S) (h : Tunnel N K w u v)
    (edge : Edge N u v) (p : (u ∈ S ∧ u = a') ∨ (u ∉ S ∧ Pred N S a' u)) :
    Link N S a' w := by
  induction h with
  | here =>
    rcases p with ⟨_,rfl⟩|⟨g,m⟩
    · exact .edge edge
    · exact .join g m.1 (.edge edge)
  | @step x y z pred e f m ih =>
    have g : Pred N S a' y := by
      constructor
      · rcases p with ⟨_,rfl⟩|⟨g,u⟩
        · exact .edge edge
        · exact .join g u.1 (.edge edge)
      · intro b hb h
        obtain ⟨c,r,d⟩ := h.last
        obtain rfl := pred _ r
        rcases d with rfl|⟨k,u⟩
        · exact (p.resolve_right (fun z => z.1 hb)).2
        · exact (p.resolve_left (fun z => k z.1)).2.2 _ hb u
    by_cases k : y ∈ S
    · obtain ⟨a,n,l,j⟩ := next_unique s.1 e f (m.next s.1 endp)
      exact (s.2 y ⟨k,⟨_,n,l⟩,fun _ h _ b m k => (j _ h m).trans (j _ b k).symm,
        fun _ h _ b m k => (g.2 _ h m).trans (g.2 _ b k).symm⟩).elim
    · exact ih e (Or.inr ⟨k,g⟩)

end
end MasnHardnessChallenge
