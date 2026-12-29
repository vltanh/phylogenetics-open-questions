module

public import CommonLevelOne.ComponentDefs
public import CommonLevelOne.Main

@[expose] public section

namespace CommonLevelOne

variable {V W : Type}

private theorem edge_walk (E : W → Equation V) (e : W) :
    SignedWalk E (E e).left (E e).right (E e).parity := by
  have he : Adjacent E (E e).left (E e).right (E e).parity := ⟨e,Or.inl ⟨rfl,rfl,rfl⟩⟩
  simpa using SignedWalk.step he (.nil _)

theorem append_walk (E : W → Equation V) {u v w : Option V} {p q : Bool}
    (a : SignedWalk E u v p) (b : SignedWalk E v w q) :
    SignedWalk E u w (Bool.xor p q) := by
  induction a with
  | nil => simpa using b
  | step edge _ ih =>
    rw [Bool.xor_assoc]
    exact .step edge (ih b)

theorem reverse_walk (E : W → Equation V) {u v : Option V} {p : Bool}
    (a : SignedWalk E u v p) : SignedWalk E v u p := by
  induction a with
  | nil => exact .nil _
  | @step u v w p q edge _ ih =>
    have rev : Adjacent E v u p := by
      obtain ⟨e,⟨hu,hv,hp⟩|⟨hu,hv,hp⟩⟩ := edge
      · exact ⟨e, Or.inr ⟨hv,hu,hp⟩⟩
      · exact ⟨e, Or.inl ⟨hv,hu,hp⟩⟩
    have back : SignedWalk E v u p := by simpa using SignedWalk.step rev (.nil _)
    rw [Bool.xor_comm]
    exact append_walk E ih back

theorem leader_walk (E : W → Equation V) (u : Option V) :
    ∃ p, SignedWalk E u (leader E u) p := by
  have h : u ∈ members E u := ⟨false,.nil _⟩
  have hs : (members E u).Nonempty := ⟨u,h⟩
  change pick (members E u) ∈ members E u
  unfold pick
  split
  · assumption
  · exact hs.choose_spec

theorem leader_none (E : W → Equation V) : leader E none = none := by
  have h : none ∈ members E none := ⟨false,.nil _⟩
  simp [leader,pick,h]

theorem common_leader (E : W → Equation V) {u v : Option V} {p : Bool}
    (walk : SignedWalk E u v p) : leader E u = leader E v := by
  apply congrArg pick
  ext z
  constructor
  · rintro ⟨q,w⟩
    exact ⟨_,append_walk E (reverse_walk E walk) w⟩
  · rintro ⟨q,w⟩
    exact ⟨_,append_walk E walk w⟩

theorem feasible_iff_balanced (E : W → Equation V) :
    (∃ σ, Feasible E σ) ↔ Balanced E := by
  constructor
  · intro hs u walk
    exact odd_closed_walk_obstruction E u walk hs
  · intro balanced
    choose p path using leader_walk E
    have hn : p none = false := by
      have h := path none
      rw [leader_none] at h
      cases he : p none with
      | false => rfl
      | true => exact (balanced none (he ▸ h)).elim
    let σ := fun v => p (some v)
    have hp (u) : Atom.vertexValue σ u = p u := by
      cases u with
      | none => exact hn.symm
      | some => rfl
    refine ⟨σ,?_⟩
    intro e
    have edge := edge_walk E e
    have hr := common_leader E edge
    have h := path (E e).left
    rw [hr] at h
    have loop := append_walk E (append_walk E edge (path _)) (reverse_walk E h)
    have bit : Bool.xor (Bool.xor (E e).parity (p (E e).right)) (p (E e).left) ≠ true :=
      fun h => balanced _ (h ▸ loop)
    unfold Equation.Holds
    rw [hp,hp]
    have rule : ∀ a b c : Bool, Bool.xor (Bool.xor c b) a ≠ true → Bool.xor a b = c := by decide
    exact rule _ _ _ bit

theorem flip_feasible (E : W → Equation V) (σ : V → Bool) (sat : Feasible E σ)
    (f : Option V → Bool) (fixed : f none = false) :
    Feasible E (flipBy E σ f) := by
  have atVertex (u) : Atom.vertexValue (flipBy E σ f) u =
      Bool.xor (Atom.vertexValue σ u) (f (leader E u)) := by
    cases u with
    | none => simp [leader_none,fixed,Atom.vertexValue]
    | some => rfl
  intro e
  unfold Equation.Holds
  rw [atVertex,atVertex,common_leader E (edge_walk E e)]
  have rule : ∀ x y z : Bool, Bool.xor (Bool.xor x z) (Bool.xor y z) = Bool.xor x y := by decide
  rw [rule]
  exact sat e

theorem flip_complete (E : W → Equation V) (σ τ : V → Bool)
    (hs : Feasible E σ) (ht : Feasible E τ) :
    ∃ f, f none = false ∧ τ = flipBy E σ f := by
  refine ⟨fun u => Bool.xor (Atom.vertexValue σ u) (Atom.vertexValue τ u),rfl,?_⟩
  funext v
  obtain ⟨p,hp⟩ := leader_walk E (some v)
  have rule : ∀ a b c d z : Bool, Bool.xor a b = z → Bool.xor c d = z →
      c = Bool.xor a (Bool.xor b d) := by decide
  exact rule _ _ _ _ _ (signedWalk_sound E σ hs hp) (signedWalk_sound E τ ht hp)

theorem readout_count [Finite V] {B : Type} (E : W → Equation V)
    (see : V → Prop) (read : (V → Bool) → B) (σ : V → Bool) (hs : Feasible E σ)
    (faithful : ∀ x y, read x = read y ↔ ∀ v, see v → x v = y v) :
    Nat.card {b : B // ∃ τ, Feasible E τ ∧ read τ = b} =
      2 ^ Nat.card (FreeVisible E see) := by
  classical
  let live (u : Option V) := u ≠ none ∧ ∃ v, see v ∧ leader E (some v) = u
  let extend (a : FreeVisible E see → Bool) (u : Option V) :=
    if h : live u then a ⟨u,h⟩ else false
  have fixed (a) : extend a none = false := by simp [extend,live]
  let output (a : FreeVisible E see → Bool) :
      {b : B // ∃ τ, Feasible E τ ∧ read τ = b} :=
    ⟨read (flipBy E σ (extend a)), _, flip_feasible E σ hs (extend a) (fixed a),rfl⟩
  have bij : Function.Bijective output := by
    constructor
    · intro a b he
      have hread := (faithful _ _).mp (congrArg Subtype.val he)
      funext u
      obtain ⟨v,hv,hu⟩ := u.property.2
      have eq := Bool.xor_right_inj.mp (show Bool.xor (σ v) (extend a (leader E (some v))) =
        Bool.xor (σ v) (extend b (leader E (some v))) from hread v hv)
      rw [hu] at eq
      have hl : live u.val := u.property
      simpa [extend,hl] using eq
    · rintro ⟨b,τ,ht,rfl⟩
      obtain ⟨f,hf,rfl⟩ := flip_complete E σ τ hs ht
      let a := fun u : FreeVisible E see => f u.val
      refine ⟨a,Subtype.ext ?_⟩
      apply (faithful _ _).mpr
      intro v hv
      change Bool.xor (σ v) (extend a (leader E (some v))) =
        Bool.xor (σ v) (f (leader E (some v)))
      rw [Bool.xor_right_inj]
      by_cases h : leader E (some v) = none
      · rw [h,fixed,hf]
      · have hl : live (leader E (some v)) := ⟨h,v,hv,rfl⟩
        simp [extend,hl,a]
  rw [← Nat.card_congr (Equiv.ofBijective output bij), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

private theorem sum_cost (E : W → Equation V) (σ : V → Bool) (cost : V → Bool → ℚ)
    (S : Finset V) (f : Option V → Bool) [DecidableEq V] :
    (∑ u ∈ S.image (fun v => leader E (some v)), classCost E σ cost S u (f u)) =
      ∑ v ∈ S, cost v (flipBy E σ f v) := by
  let g := fun v => leader E (some v)
  have maps : ∀ v ∈ S, g v ∈ S.image g := fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun v => cost v (flipBy E σ f v))]
  apply Finset.sum_congr rfl
  intro u _
  unfold classCost
  refine Finset.sum_congr ?_ ?_
  · ext v
    simp [g]
  intro v hv
  have he := (Finset.mem_filter.mp hv).2
  change leader E (some v) = u at he
  simp only [flipBy,he]

theorem minimum_cost (E : W → Equation V) (σ : V → Bool) (sat : Feasible E σ)
    (cost : V → Bool → ℚ) (S : Finset V) :
    Feasible E (flipBy E σ (cheapest E σ cost S)) ∧
    ∀ τ, Feasible E τ →
      (∑ v ∈ S, cost v (flipBy E σ (cheapest E σ cost S) v)) ≤ ∑ v ∈ S, cost v (τ v) := by
  classical
  have hn : cheapest E σ cost S none = false := by simp [cheapest]
  refine ⟨flip_feasible E σ sat _ hn,?_⟩
  intro τ ht
  obtain ⟨f,hf,rfl⟩ := flip_complete E σ τ sat ht
  rw [← sum_cost,← sum_cost]
  apply Finset.sum_le_sum
  intro u _
  by_cases h : u = none
  · rw [h,hn,hf]
  let c := classCost E σ cost S u
  have hc : cheapest E σ cost S u = decide (c true < c false) := by simp [cheapest,h,c]
  rw [hc]
  change c _ ≤ c _
  by_cases hlt : c true < c false
  · cases f u <;> simp [hlt,hlt.le]
  · cases f u <;> simp [hlt,le_of_not_gt hlt]

end CommonLevelOne
