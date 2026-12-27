module

public import SampledNetwork.Applications

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}
variable [Fintype X]


namespace Network

abbrev Token (V : Type) := Option (Finset V × (V → V))

def tokens [DecidableEq V] (N : Network V X) : Finset (Token V) :=
  insert none (N.activeStates.image some)

def covers_token (N : Network V X) (s : V → V) : Token V → Prop
  | none => True
  | some (B,r) => ∀ y ∈ B, N.retic y → r y = s y

variable [DecidableEq V]

lemma active_larger {B : Finset V} (hb : B ∈ N.activeBlocks S) :
    B ∈ N.activeBlocks univ := by
  obtain ⟨m,a,b⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨m,a,b.trans (card_le_card ?_)⟩
  intro e he
  obtain ⟨p,d,x,_,z⟩ := at_outlet.mp he
  exact at_outlet.mpr ⟨p,d,x,mem_univ _,z⟩

lemma token_mass {Ω : Type} [Fintype Ω] {m : ℕ} {w : Fin m → Ω → ℝ} {β : ℝ}
    {sw : Fin m → Ω → V → V} (nonneg : ∀ i x, 0 ≤ w i x)
    (total : ∀ i, (∑ x, w i x) = 1) (upper : β ≤ 1) (law : N.marginal w sw β)
    (z : Token V) (hz : z ∈ N.tokens) (i : Fin m) :
    β ≤ eventMass (w i) (fun x => N.covers_token (sw i x) z) := by
  rcases mem_insert.mp hz with rfl|m
  · exact upper.trans (mass_all (total i) fun _ => trivial).ge
  obtain ⟨⟨B,r⟩,hr,rfl⟩ := mem_image.mp m
  obtain ⟨D,hD,hr⟩ := mem_biUnion.mp hr
  obtain ⟨k,hk,eq⟩ := mem_image.mp hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
  obtain ⟨m,big,_⟩ := mem_filter.mp hD
  refine le_trans (law _ m big s (mem_filter.mp hs).2 i) (mass_mono (nonneg i) ?_)
  intro x a v hv n
  simpa [hv,n] using a v hv n

variable [DecidableEq X]

lemma supported_token (h : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k)
    (p : Finset X × Finset (Finset X)) (m : p ∈ N.support) :
    ∃ z ∈ N.tokens, ∀ t, N.legalSwitch t → N.covers_token t z → p ∈ N.patterns t := by
  obtain ⟨s,hs,pres⟩ := mem_biUnion.mp m
  obtain ⟨A,hA,rfl⟩ := mem_image.mp pres
  have legal := (mem_filter.mp hs).2
  obtain ⟨_,lo,up⟩ := mem_filter.mp hA
  have ne : A.Nonempty := card_pos.mp (by omega)
  have small : (N.activeBlocks A).card ≤ 1 := by
    have := (Proof.count_local_restrictions N h A ne k level).1
    omega
  have same (t : V → V) (ht : N.legalSwitch t)
      (e : ∀ B ∈ N.activeBlocks A, ∀ v ∈ B, N.retic v → s v = t v) :
      (A,N.projectedClusters s A) ∈ N.patterns t := by
    rw [Proof.local_switching N h A ne s t legal ht e]
    exact mem_image.mpr ⟨A,hA,rfl⟩
  by_cases ex : (N.activeBlocks A).Nonempty
  · obtain ⟨B,hB⟩ := ex
    have z : (B,N.locals B s) ∈ N.activeStates := mem_biUnion.mpr
      ⟨B,active_larger hB,mem_image.mpr ⟨_,mem_image.mpr ⟨s,hs,rfl⟩,rfl⟩⟩
    refine ⟨some _,mem_insert_of_mem (mem_image_of_mem some z),?_⟩
    intro t ht a
    apply same t ht
    intro C m
    obtain rfl := card_le_one.mp small _ hB _ m
    intro v hv n
    simpa [locals,hv,n] using a v hv n
  exact ⟨none,mem_insert_self ..,fun t ht _ => same t ht (fun B m => (ex ⟨B,m⟩).elim)⟩

lemma few_tokens (h : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k) :
    ∃ A ⊆ N.tokens, A.card ≤ min N.support.card (1 + (Fintype.card X - 1) / 2 * 2^k) ∧
      ∀ p ∈ N.support, ∃ z ∈ A, ∀ t, N.legalSwitch t → N.covers_token t z → p ∈ N.patterns t := by
  choose f hf help using fun p : ↥N.support => supported_token h k level p.val p.property
  let A := N.support.attach.image f
  have sub : A ⊆ N.tokens := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact hf p
  refine ⟨A,sub,le_min ?_ ?_,fun p m => ⟨f ⟨p,m⟩,
    mem_image_of_mem _ (mem_attach _ _),help ⟨p,m⟩⟩⟩
  · exact le_trans card_image_le (card_attach).le
  apply le_trans (card_le_card sub)
  unfold tokens
  apply le_trans (card_insert_le ..)
  rw [add_comm]
  exact Nat.add_le_add_left (le_trans card_image_le (active_bound h level)) _


end Network

namespace Proof

/-- Theorem `thm:trees`. Small tree restrictions share a bounded family of witnesses. -/
theorem sampled_trees {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (β : ℝ)
    (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β) :
    productMass w (fun a => recovered 0 (fun i => N.patterns (sw i (a i))) ≠ N.support) ≤
      ((min N.support.card (1 + (Fintype.card X - 1) / 2 * 2^k) : ℕ) : ℝ) *
        Real.exp (-(m : ℝ) * β) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Finset X × Finset (Finset X))),
      (∀ a, changeCount (fun i => N.patterns (sw i (a i))) (D a) ≤ b) →
      2 * (b : ℝ) < m * β →
      productMass w (fun a => recovered b (D a) ≠ N.support) ≤
        ((min N.support.card (1 + (Fintype.card X - 1) / 2 * 2^k) : ℕ) : ℝ) * risk m β b := by
  obtain ⟨A,sub,card,good⟩ := Network.few_tokens hN k level
  let ev (z : Network.Token V) (i : Fin m) (x : Ω) := N.covers_token (sw i x) z
  let R (i : Fin m) (x : Ω) := N.patterns (sw i x)
  have clean (i : Fin m) (x : Ω) : R i x ⊆ N.support :=
    fun _ hp => mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,legal i x⟩,hp⟩
  have mass (z) (hz : z ∈ A) (i) : β ≤ eventMass (w i) (ev z i) :=
    Network.token_mass nonneg total hβ.2 law z (sub hz) i
  have covered : ∀ p ∈ N.support, ∃ z ∈ A, ∀ i x, ev z i x → p ∈ R i x := by
    intro p m
    obtain ⟨z,hz,e⟩ := good p m
    exact ⟨z,hz,fun i x => e _ (legal i x)⟩
  constructor
  · exact le_trans (witness_union_bound w β hβ nonneg total N.support A ev R clean mass covered)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Real.exp_pos _).le)
  intro b D budget margin
  exact le_trans (witness_replacement_bound w β hβ nonneg total N.support A ev R
    clean mass covered D b budget margin)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Real.exp_pos _).le)

end Proof

end

end SampledNetwork
