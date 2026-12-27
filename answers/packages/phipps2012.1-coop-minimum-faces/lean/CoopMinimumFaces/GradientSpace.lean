module

public import CoopMinimumFaces.Opposite
public import CoopMinimumFaces.Corner

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {r : Fin n → D} {σ : Perm D} {m m' c c' : Mask D} {V : Set D}

def paint (A : Set (Set D)) (f : A → Bit) : Mask D :=
  fun v => if h : v ∈ A then f ⟨v,h⟩ else 0

theorem paint_val {A : Set (Set D)} (f : A → Bit) (x : A) : paint A f x = f x := by
  simp [paint]

theorem onto_equal {A B : Type} [Finite A] [Finite B] (h : Nat.card A = Nat.card B)
    {f : A → B} (hi : Function.Injective f) : Function.Surjective f := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,h⟩).2

theorem bit_cross (a b c d : Bit) (e : a+b = c+d) (h : a = c) : b = d :=
  add_left_cancel ((congrArg (fun x => x + b) h.symm).trans e)

variable [Finite D]

theorem flux_congr (e : ∀ v ∈ M.edges, m v = m' v) (h : V ∈ M.vertices) :
    flux M m V = flux M m' V := by
  obtain ⟨x,hx,rfl⟩ := h
  exact sum_congr rfl fun _ hy => e _ (pair_mem (own_active hx (mem_tab.mp hy)))

theorem fill (x : D) (hx : x ∈ M.darts) (hj : joined M)
    (A : Finset (Set D)) (sub : A ⊆ tab M.vertices) (z : Mask D) :
    ∃ m, ∀ V ∈ M.vertices, V ≠ vertex M x →
      flux M m V = if V ∈ A then z V else 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert V A hv ih =>
    obtain ⟨hs, hsub⟩ := insert_subset_iff.mp sub
    obtain ⟨m,hm⟩ := ih hsub
    obtain ⟨y, hy, e⟩ := mem_tab.mp hs
    change vertex M y = V at e
    obtain ⟨p,hp⟩ := walk.of_linked hx (hj hx hy)
    rcases bit_cases (z V) with h | h
    · refine ⟨m, fun W hw hn => ?_⟩
      rw [hm _ hw hn]
      by_cases he : W = V
      · simp [he, h]
      · simp [he]
    · refine ⟨manifest M p + m, fun W hw hn => ?_⟩
      rw [flux_add, hp.odd _ hw, hm _ hw hn, e]
      by_cases he : W = V
      · subst W
        simp [dot, Ne.symm hn, hv, h]
      · simp [dot, Ne.symm hn, he, Ne.symm he]

theorem joined.gradient_unique (hj : joined M) (hx : x ∈ M.darts)
    (h : c (vertex M x) = c' (vertex M x))
    (e : ∀ v ∈ M.edges, gradient M c v = gradient M c' v) :
    ∀ v ∈ M.vertices, c v = c' v := by
  rintro _ ⟨y,hy,rfl⟩
  refine hj.spread (p := fun a => c (vertex M a) = c' (vertex M a)) ?_ ?_ hx h hy
  · intro a _ ha
    simpa using ha
  · intro a ha eq
    have ee := e _ (pair_mem ha)
    rw [gradient_edge _ _ ha, gradient_edge _ _ ha] at ee
    exact bit_cross _ _ _ _ ee eq

def hidden (M : CombinatorialMap D) (t : Fin n → D) :=
  M.vertices \ Set.range (vertex M ∘ t)

omit [Finite D] in
theorem hidden_iff : V ∈ hidden M t ↔ V ∈ M.vertices ∧ ∀ i, vertex M (t i) ≠ V := by
  simp [hidden, Set.mem_range]

namespace Opposed

variable (P : Opposed M N t r σ)
include P

theorem hidden_card : (hidden M t).ncard + n = M.vertices.ncard := by
  have hi : Function.Injective (vertex M ∘ t) := fun _ _ e => P.sep (vertex_eq.mp e)
  have sub : Set.range (vertex M ∘ t) ⊆ M.vertices := by
    rintro _ ⟨i, rfl⟩
    exact class_mem (P.live i)
  have h := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [Set.ncard_range_of_injective hi, Nat.card_fin] at h
  exact h

theorem gradient_complete (i : Fin n) (h : ∀ V ∈ hidden M t, flux M m V = 0) :
    ∃ c, ∀ e ∈ M.edges, gradient N c e = m e := by
  let H := hidden M t
  let v := vertex N (r i)
  let A := N.vertices \ {v}
  have cardA : A.ncard + 1 = N.vertices.ncard := by
    have sub : ({v} : Set (Set D)) ⊆ N.vertices := Set.singleton_subset_iff.mpr (class_mem (P.gaps i))
    simpa [A] using Set.ncard_sdiff_add_ncard_of_subset sub
  have card : Nat.card ((A → Bit) × (H → Bit)) = Nat.card (M.edges → Bit) := by
    have hsize : A.ncard + H.ncard = M.edges.ncard := by
      have := P.size
      have hh : H.ncard + n = M.vertices.ncard := P.hidden_card
      omega
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← pow_add, hsize]
  have lift : ∀ f : H → Bit, ∃ l, ∀ u : H, flux M l u.val = f u := by
    intro f
    have sub : tab H ⊆ tab M.vertices :=
      fun _ h => mem_tab.mpr (hidden_iff.mp (mem_tab.mp h)).1
    obtain ⟨l,hl⟩ := fill _ (P.live i) P.joinedM _ sub (paint H f)
    refine ⟨l, fun u => ?_⟩
    obtain ⟨hu,hn⟩ := hidden_iff.mp u.property
    rw [hl _ hu (hn i).symm, ite_eq_left (mem_tab.mpr u.property), paint_val]
  choose rep spec using lift
  let defect := fun f => if f = 0 then (0 : Mask D) else rep f
  have effect : ∀ f (u : H), flux M (defect f) u.val = f u := by
    intro f u
    by_cases h : f = 0
    · simp [defect,h]
    · simpa [defect,h] using spec f u
  let add := fun b : (A → Bit) × (H → Bit) => gradient N (paint A b.1) + defect b.2
  let F := fun (b : (A → Bit) × (H → Bit)) (e : M.edges) => add b e.val
  have read : ∀ b (u : H), flux M (add b) u.val = b.2 u := by
    intro b u
    obtain ⟨hu,hn⟩ := hidden_iff.mp u.property
    unfold add
    rw [flux_add, P.hidden_flux _ hu hn, zero_add, effect]
  have inj : Function.Injective F := by
    rintro ⟨p,f⟩ ⟨q,g⟩ e
    have eq : ∀ a ∈ M.edges, add (p,f) a = add (q,g) a :=
      fun a ha => congrFun e ⟨a,ha⟩
    have ef : f = g := by
      funext u
      have hh := flux_congr eq (hidden_iff.mp u.property).1
      rw [read,read] at hh
      exact hh
    subst g
    have grad : ∀ a ∈ N.edges, gradient N (paint A p) a = gradient N (paint A q) a := by
      rintro _ ⟨a,ha,rfl⟩
      have h' : a ∈ M.darts := P.darts ▸ ha
      change gradient _ _ (CoopMinimumFaces.edge N a) = gradient _ _ (CoopMinimumFaces.edge N a)
      rw [P.edge]
      exact add_right_cancel (eq _ (pair_mem h'))
    have pin : paint A p v = paint A q v := by simp [paint, A]
    have ce := P.joinedN.gradient_unique (P.gaps i) pin grad
    have ep : p = q := by
      funext u
      have hh := ce _ u.property.1
      rw [paint_val, paint_val] at hh
      exact hh
    rw [ep]
  obtain ⟨⟨p,f⟩, ef⟩ := onto_equal card inj (fun e => m e.val)
  have eq : ∀ a ∈ M.edges, add (p,f) a = m a := fun a ha => congrFun ef ⟨a,ha⟩
  have ef0 : f = 0 := by
    funext u
    have hh := flux_congr eq (hidden_iff.mp u.property).1
    rw [read, h _ u.property] at hh
    exact hh
  subst f
  exact ⟨paint A p, fun _ ha => by simpa [add, defect] using eq _ ha⟩

end Opposed

end
end CoopMinimumFaces
