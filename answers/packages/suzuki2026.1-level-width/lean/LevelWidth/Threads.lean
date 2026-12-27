module

public import LevelWidth.PackingDefs

set_option autoImplicit false

@[expose] public section

namespace LevelWidthProof

open LevelWidth

variable {V : Type} {E : V → V → Prop} {a b : V} {S T : Set V}
    {z : Option V} {f : V → Bool}

private theorem weaken (h : Respects E S z f) (sub : T ⊆ S) : Respects E T z f :=
  fun x hx y hy => h x (sub hx) y (sub hy)

private theorem ends (p : Thread E a b S) : a ∈ S ∧ b ∈ S := by
  induction p with
  | tip x => exact ⟨rfl,rfl⟩
  | step _ _ _ ih => exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ ih.2⟩

private theorem unbroken (p : Thread E a b S) (h : Respects E S z f)
    (ok : ∀ x ∈ S, some x ≠ z) : ∀ x ∈ S, f x = f b := by
  induction p with
  | tip x =>
    intro y hy
    exact congrArg f (show y = x from hy)
  | @step x y u U edge rest _ ih =>
    have sub : U ⊆ insert x U := Set.subset_insert _ _
    have tail := ih (weaken h sub) (fun v hv => ok _ (sub hv))
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · have i := sub (ends rest).1
      exact (h _ (Set.mem_insert _ _) _ i (ok _ (Set.mem_insert _ _)) (ok _ i) edge).trans
        (tail _ (ends rest).1)
    · exact tail _ hv

private theorem either_end (p : Thread E a b S) (h : Respects E S z f) :
    ∀ x ∈ S, some x ≠ z → (some a ≠ z ∧ f x = f a) ∨ (some b ≠ z ∧ f x = f b) := by
  induction p with
  | tip u =>
    intro v hv hn
    have eq : v = u := hv
    subst v
    exact .inl ⟨hn,rfl⟩
  | @step x y u U edge rest fresh ih =>
    have sub : U ⊆ insert x U := Set.subset_insert _ _
    have tail := weaken h sub
    intro v hv hn
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact .inl ⟨hn,rfl⟩
    by_cases hx : some x = z
    · have intact : ∀ i ∈ U, some i ≠ z := by
        intro i hi eq
        exact fresh ((Option.some.inj (eq.trans hx.symm)) ▸ hi)
      exact .inr ⟨intact u (ends rest).2, unbroken rest tail intact v hv⟩
    rcases ih tail v hv hn with ⟨hy,he⟩|k
    · exact .inl ⟨hx, he.trans (h x (Set.mem_insert _ _) y (sub (ends rest).1) hx hy edge).symm⟩
    · exact .inr k

theorem cycle_solid {V : Type} {E : V → V → Prop} {a b : V} {S : Set V}
    (path : Thread E a b S) (edge : E a b) : Solid E S := by
  intro z paint h x hx y hy nx ny
  have ex := either_end path h x hx nx
  have ey := either_end path h y hy ny
  have e := h a (ends path).1 b (ends path).2
  rcases ex with ⟨ha,xa⟩|⟨hb,xb⟩ <;> rcases ey with ⟨ha',ya⟩|⟨hb',yb⟩
  · exact xa.trans ya.symm
  · exact xa.trans ((e ha hb' edge).trans yb.symm)
  · exact xb.trans ((e ha' hb edge).symm.trans ya.symm)
  · exact xb.trans yb.symm

private def railUnion (E : V → V → Prop) (a b : V) : Set V :=
  {v | ∃ U : Set V, v ∈ U ∧ Thread E a b U}

private theorem all_solid (edge : E a b) (distinct : a ≠ b) :
    Solid E (railUnion E a b) := by
  rintro z paint h x ⟨S,hx,p⟩ y ⟨T,hy,q⟩ nx ny
  have side : ∃ u, u ∈ S ∧ u ∈ T ∧ some u ≠ z := by
    by_cases ha : some a = z
    · exact ⟨b,(ends p).2,(ends q).2,fun hb => distinct (Option.some.inj (ha.trans hb.symm))⟩
    · exact ⟨a,(ends p).1,(ends q).1,ha⟩
  obtain ⟨u,hs,ht,nu⟩ := side
  have l : S ⊆ railUnion E a b := fun _ hv => ⟨S,hv,p⟩
  have r : T ⊆ railUnion E a b := fun _ hv => ⟨T,hv,q⟩
  exact (cycle_solid p edge z paint (weaken h l) _ hx _ hs nx nu).trans
    (cycle_solid q edge z paint (weaken h r) _ ht _ hy nu ny)

theorem route_load {V J B : Type} [Finite V] [Fintype J] {weight : J → ℕ}
    {f : J → B} {G : View V} {k : ℕ} (r : Routing G weight f)
    (low : AtMost G k) : Fits weight f k := by
  intro b
  let U := railUnion G.edge (r.src b) (r.dst b)
  have inU : ∀ t : Token weight, f t.1 = b → r.mark t ∈ U := by
    intro t ht
    obtain ⟨T,mem,path⟩ := r.route t
    rw [ht] at path
    exact ⟨T,mem,path⟩
  let charge : {t : Token weight // f t.1 = b} → {v : V // G.retic v ∧ v ∈ U} :=
    fun t => ⟨r.mark t.val,r.retic t.val,inU _ t.property⟩
  have inj : Function.Injective charge := fun _ _ h =>
    Subtype.ext (r.mark.injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective charge inj).trans
    (low U (all_solid (r.rail b) (r.distinct b)))

theorem lift_level {V J B : Type} [Finite V] [Fintype J] {weight : J → ℕ}
    {f : J → B} {G : View V} {k : ℕ} (r : Lift G weight f)
    (fit : Fits weight f k) : AtMost G k := by
  classical
  intro U hU
  let T := {v : V // G.retic v ∧ v ∈ U}
  have rep : ∀ v : T, ∃ t, r.mark t = v.val := fun v => (r.exactRetics v.val).1 v.property.1
  choose which hw using rep
  by_cases ne : Nonempty T
  · obtain ⟨x⟩ := ne
    have common (v : T) : f (which v).1 = f (which x).1 := by
      by_contra diff
      obtain ⟨del,paint,keep,hv,hx,bad⟩ := r.separate (which v) (which x) diff
      rw [hw v] at hv bad
      rw [hw x] at hx bad
      exact bad (hU del paint (weaken keep (Set.subset_univ U)) _ v.property.2 _ x.property.2 hv hx)
    let recover : T → {t : Token weight // f t.1 = f (which x).1} := fun v => ⟨which v, common v⟩
    have inj : Function.Injective recover := by
      intro v u eq
      apply Subtype.ext
      exact (hw v).symm.trans ((congrArg r.mark (show which v = which u from
        congrArg Subtype.val eq)).trans (hw u))
    exact (Nat.card_le_card_of_injective recover inj).trans (fit _)
  · have : IsEmpty T := not_nonempty_iff.mp ne
    change Nat.card T ≤ _
    let _ : Fintype T := Fintype.ofFinite T
    simp [Nat.card_eq_fintype_card]

theorem packing_threshold {V J B : Type} [Finite V] [Fintype J]
    (inputs : View V → Prop) (weight : J → ℕ) (k : ℕ)
    (trace : ∀ G, inputs G → ∃ f : J → B, Nonempty (Routing G weight f))
    (build : ∀ f : J → B, ∃ G, inputs G ∧ Nonempty (Lift G weight f)) :
    (∃ G, inputs G ∧ AtMost G k) ↔ ∃ f : J → B, Fits weight f k := by
  constructor
  · rintro ⟨G,hG,low⟩
    obtain ⟨f,⟨r⟩⟩ := trace G hG
    exact ⟨f,route_load r low⟩
  · rintro ⟨f,hf⟩
    obtain ⟨G,hG,⟨r⟩⟩ := build f
    exact ⟨G,hG,lift_level r hf⟩

end LevelWidthProof
