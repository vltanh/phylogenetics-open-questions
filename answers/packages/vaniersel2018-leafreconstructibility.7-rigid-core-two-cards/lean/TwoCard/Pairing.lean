import Mathlib

/-! A regular leaf-parent splice is equivalent to a core pairing with
disjoint oriented marked edges. Pairing surgery gives the inverse maps. -/

namespace TwoCard

-- BEGIN PAIRING SHARED DEFINITIONS
structure Pairing (S : Type*) where
  mate : S → S
  involutive : Function.Involutive mate
  noFixed : ∀ s, mate s≠s

def flip {Label : Type*} (t : Label×Bool) : Label×Bool := (t.1,!t.2)

def outerPort : Bool → Fin 4
  | false => 0
  | true => 1

def outer {Core Label : Type*} (t : Label×Bool) : Core⊕(Label×Fin 4) :=
  .inr (t.1,outerPort t.2)

structure RegularSplice (Core Label : Type*) where
  pairing : Pairing (Core⊕(Label×Fin 4))
  pendant : ∀ i, pairing.mate (.inr (i,2))=.inr (i,3)
  outer_core : ∀ t : Label×Bool, ∃ c, pairing.mate (outer t)=.inl c

structure MarkedPairing (Core Label : Type*) where
  pairing : Pairing Core
  ends : (Label×Bool) ↪ Core
  paired : ∀ i, pairing.mate (ends (i,false))=ends (i,true)
-- END PAIRING SHARED DEFINITIONS

@[ext] theorem Pairing.ext {S : Type*} {P Q : Pairing S}
    (h : ∀ s, P.mate s=Q.mate s) : P=Q := by
  cases P
  cases Q
  have hm := funext h
  cases hm
  rfl

theorem Pairing.injective {S : Type*} (P : Pairing S) :
    Function.Injective P.mate := P.involutive.injective

instance {S : Type*} [Finite S] : Finite (Pairing S) :=
  Finite.of_injective Pairing.mate (by
    intro P Q h
    exact Pairing.ext (fun s => congrFun h s))

def Pairing.transport {S T : Type*} (P : Pairing S) (e : S≃T) : Pairing T where
  mate t := e (P.mate (e.symm t))
  involutive t := by simp only [Equiv.symm_apply_apply,P.involutive _,Equiv.apply_symm_apply]
  noFixed t := by
    intro h
    apply P.noFixed (e.symm t)
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using h

@[simp] theorem Pairing.transport_symm {S T : Type*}
    (P : Pairing S) (e : S≃T) : (P.transport e).transport e.symm=P := by
  apply Pairing.ext
  intro s
  simp only [Pairing.transport,Equiv.symm_symm,Equiv.symm_apply_apply]

@[simp] theorem Pairing.transport_symm_first {S T : Type*}
    (P : Pairing T) (e : S≃T) : (P.transport e.symm).transport e=P := by
  simpa only [Equiv.symm_symm] using P.transport_symm e.symm

def pairingCongr {S T : Type*} (e : S≃T) : Pairing S ≃ Pairing T where
  toFun P := P.transport e
  invFun P := P.transport e.symm
  left_inv P := P.transport_symm e
  right_inv P := P.transport_symm_first e

@[simp] theorem flip_flip {Label : Type*} (t : Label×Bool) : flip (flip t)=t := by
  rcases t with ⟨i,b⟩
  cases b <;> rfl

theorem flip_ne {Label : Type*} (t : Label×Bool) : flip t≠t := by
  rcases t with ⟨i,b⟩
  cases b <;> simp [flip]

theorem outer_injective {Core Label : Type*} :
    Function.Injective (@outer Core Label) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [outer,outerPort] at h ⊢ <;> exact h

@[ext] theorem RegularSplice.ext {Core Label : Type*}
    {R S : RegularSplice Core Label} (h : R.pairing=S.pairing) : R=S := by
  cases R
  cases S
  cases h
  rfl

@[ext] theorem MarkedPairing.ext {Core Label : Type*}
    {M N : MarkedPairing Core Label}
    (hQ : M.pairing=N.pairing) (hE : ∀ t, M.ends t=N.ends t) : M=N := by
  have he : M.ends=N.ends := by ext t; exact hE t
  cases M
  cases N
  cases hQ
  cases he
  rfl

instance {Core Label : Type*} [Finite Core] [Finite Label] :
    Finite (RegularSplice Core Label) :=
  Finite.of_injective RegularSplice.pairing (fun _ _ h => RegularSplice.ext h)

instance {Core Label : Type*} [Finite Core] [Finite Label] :
    Finite (MarkedPairing Core Label) :=
  Finite.of_injective (fun M : MarkedPairing Core Label => (M.pairing,M.ends)) (by
    intro M N h
    apply MarkedPairing.ext (congrArg Prod.fst h)
    intro t
    exact congrArg (fun E : (Label×Bool)↪Core => E t) (congrArg Prod.snd h))

namespace RegularSplice

variable {Core Label : Type*} (R : RegularSplice Core Label)

noncomputable def endpoint (t : Label×Bool) : Core :=
  Classical.choose (R.outer_core t)

theorem endpoint_mate (t : Label×Bool) :
    R.pairing.mate (outer t)=.inl (R.endpoint t) :=
  Classical.choose_spec (R.outer_core t)

theorem endpoint_injective : Function.Injective R.endpoint := by
  intro t u h
  apply outer_injective (Core:=Core)
  apply R.pairing.injective
  rw [R.endpoint_mate t,R.endpoint_mate u,h]

noncomputable def endpoints : (Label×Bool) ↪ Core :=
  ⟨R.endpoint,R.endpoint_injective⟩

theorem core_endpoint (t : Label×Bool) :
    R.pairing.mate (.inl (R.endpoint t))=outer t := by
  rw [← R.endpoint_mate t]
  exact R.pairing.involutive (outer t)

theorem pendant_back (i : Label) :
    R.pairing.mate (.inr (i,3))=.inr (i,2) := by
  rw [← R.pendant i]
  exact R.pairing.involutive (.inr (i,2))

theorem mate_outer_iff (c : Core) (t : Label×Bool) :
    R.pairing.mate (.inl c)=outer t ↔ c=R.endpoint t := by
  constructor
  · intro h
    have hh := congrArg R.pairing.mate h
    rw [R.pairing.involutive,R.endpoint_mate] at hh
    exact Sum.inl.inj hh
  · rintro rfl
    exact R.core_endpoint t

theorem core_partner (c : Core) (hn : ¬∃ t, R.endpoint t=c) :
    ∃ d, R.pairing.mate (.inl c)=.inl d := by
  cases hm : R.pairing.mate (.inl c) with
  | inl d => exact ⟨d,by simpa only [hm] using hm⟩
  | inr p =>
    rcases p with ⟨i,k⟩
    fin_cases k
    · exact False.elim (hn ⟨(i,false),((R.mate_outer_iff c (i,false)).mp hm).symm⟩)
    · exact False.elim (hn ⟨(i,true),((R.mate_outer_iff c (i,true)).mp hm).symm⟩)
    · change R.pairing.mate (.inl c) = .inr (i, 2) at hm
      have h := congrArg R.pairing.mate hm
      rw [R.pairing.involutive,R.pendant] at h
      cases h
    · change R.pairing.mate (.inl c) = .inr (i, 3) at hm
      have h := congrArg R.pairing.mate hm
      rw [R.pairing.involutive,R.pendant_back] at h
      cases h

theorem core_partner_unmarked {c d : Core}
    (hm : R.pairing.mate (.inl c)=.inl d) : ¬∃ t, R.endpoint t=d := by
  rintro ⟨t,ht⟩
  have h := congrArg R.pairing.mate hm
  rw [R.pairing.involutive,← ht,R.core_endpoint] at h
  unfold outer at h
  cases h

noncomputable def reduceMate (c : Core) : Core := by
  classical
  exact if h : ∃ t, R.endpoint t=c then R.endpoint (flip (Classical.choose h))
    else Classical.choose (R.core_partner c h)

theorem reduceMate_endpoint (t : Label×Bool) :
    R.reduceMate (R.endpoint t)=R.endpoint (flip t) := by
  classical
  unfold reduceMate
  split_ifs with h
  · have ht : Classical.choose h=t := R.endpoint_injective (Classical.choose_spec h)
    rw [ht]
  · exact False.elim (h ⟨t,rfl⟩)

theorem reduceMate_unmarked {c d : Core} (hn : ¬∃ t, R.endpoint t=c)
    (hm : R.pairing.mate (.inl c)=.inl d) : R.reduceMate c=d := by
  classical
  rw [reduceMate,dite_eq_right hn]
  exact Sum.inl.inj ((Classical.choose_spec (R.core_partner c hn)).symm.trans hm)

noncomputable def reduce : MarkedPairing Core Label where
  pairing :=
    { mate := R.reduceMate
      involutive := by
        intro c
        by_cases h : ∃ t, R.endpoint t=c
        · obtain ⟨t,rfl⟩ := h
          rw [R.reduceMate_endpoint,R.reduceMate_endpoint,flip_flip]
        · obtain ⟨d,hd⟩ := R.core_partner c h
          have hback : R.pairing.mate (.inl d)=.inl c := by
            rw [← hd]
            exact R.pairing.involutive (.inl c)
          rw [R.reduceMate_unmarked h hd,
            R.reduceMate_unmarked (R.core_partner_unmarked hd) hback]
      noFixed := by
        intro c hc
        by_cases h : ∃ t, R.endpoint t=c
        · obtain ⟨t,rfl⟩ := h
          rw [R.reduceMate_endpoint] at hc
          exact flip_ne t (R.endpoint_injective hc)
        · obtain ⟨d,hd⟩ := R.core_partner c h
          have he : d=c := (R.reduceMate_unmarked h hd).symm.trans hc
          apply R.pairing.noFixed (.inl c)
          simpa only [he] using hd }
  ends := R.endpoints
  paired i := by
    change R.reduceMate (R.endpoint (i,false))=R.endpoint (i,true)
    exact R.reduceMate_endpoint (i,false)

end RegularSplice

namespace MarkedPairing

variable {Core Label : Type*} (M : MarkedPairing Core Label)

theorem mate_endpoint (t : Label×Bool) :
    M.pairing.mate (M.ends t)=M.ends (flip t) := by
  rcases t with ⟨i,b⟩
  cases b with
  | false => exact M.paired i
  | true =>
    change M.pairing.mate (M.ends (i,true))=M.ends (i,false)
    rw [← M.paired i]
    exact M.pairing.involutive (M.ends (i,false))

theorem mate_unmarked {c : Core} (hn : ¬∃ t, M.ends t=c) :
    ¬∃ t, M.ends t=M.pairing.mate c := by
  rintro ⟨t,ht⟩
  apply hn
  refine ⟨flip t,?_⟩
  rw [← M.mate_endpoint t,ht,M.pairing.involutive]

noncomputable def spliceMate : Core⊕(Label×Fin 4) → Core⊕(Label×Fin 4) := by
  classical
  exact fun s => match s with
    | .inl c => if h : ∃ t, M.ends t=c then outer (Classical.choose h)
        else .inl (M.pairing.mate c)
    | .inr (i,k) =>
        if k=0 then .inl (M.ends (i,false))
        else if k=1 then .inl (M.ends (i,true))
        else if k=2 then .inr (i,3) else .inr (i,2)

theorem spliceMate_core_endpoint (t : Label×Bool) :
    M.spliceMate (.inl (M.ends t))=outer t := by
  classical
  simp only [spliceMate]
  split_ifs with h
  · have ht : Classical.choose h=t := M.ends.injective (Classical.choose_spec h)
    rw [ht]
  · exact False.elim (h ⟨t,rfl⟩)

theorem spliceMate_core_unmarked {c : Core} (hn : ¬∃ t, M.ends t=c) :
    M.spliceMate (.inl c)=.inl (M.pairing.mate c) := by
  classical
  simp only [spliceMate,dite_eq_right hn]

theorem spliceMate_outer (t : Label×Bool) :
    M.spliceMate (outer t)=.inl (M.ends t) := by
  rcases t with ⟨i,b⟩
  cases b <;> norm_num [spliceMate,outer,outerPort]

theorem spliceMate_two (i : Label) : M.spliceMate (.inr (i,2))=.inr (i,3) := by
  norm_num [spliceMate]

theorem spliceMate_three (i : Label) : M.spliceMate (.inr (i,3))=.inr (i,2) := by
  norm_num [spliceMate]

noncomputable def splice : RegularSplice Core Label where
  pairing :=
    { mate := M.spliceMate
      involutive := by
        intro s
        cases s with
        | inl c =>
          by_cases h : ∃ t, M.ends t=c
          · obtain ⟨t,rfl⟩ := h
            rw [M.spliceMate_core_endpoint,M.spliceMate_outer]
          · rw [M.spliceMate_core_unmarked h,
              M.spliceMate_core_unmarked (M.mate_unmarked h),M.pairing.involutive]
        | inr p =>
          rcases p with ⟨i,k⟩
          fin_cases k
          · change M.spliceMate (M.spliceMate (outer (i,false)))=outer (i,false)
            rw [M.spliceMate_outer,M.spliceMate_core_endpoint]
          · change M.spliceMate (M.spliceMate (outer (i,true)))=outer (i,true)
            rw [M.spliceMate_outer,M.spliceMate_core_endpoint]
          · change M.spliceMate (M.spliceMate (.inr (i, 2))) = .inr (i, 2)
            rw [M.spliceMate_two,M.spliceMate_three]
          · change M.spliceMate (M.spliceMate (.inr (i, 3))) = .inr (i, 3)
            rw [M.spliceMate_three,M.spliceMate_two]
      noFixed := by
        intro s hs
        cases s with
        | inl c =>
          by_cases h : ∃ t, M.ends t=c
          · obtain ⟨t,rfl⟩ := h
            rw [M.spliceMate_core_endpoint] at hs
            unfold outer at hs
            cases hs
          · rw [M.spliceMate_core_unmarked h] at hs
            exact M.pairing.noFixed c (Sum.inl.inj hs)
        | inr p =>
          rcases p with ⟨i,k⟩
          fin_cases k <;> norm_num [spliceMate] at hs }
  pendant := M.spliceMate_two
  outer_core t := ⟨M.ends t,M.spliceMate_outer t⟩

theorem splice_endpoint (t : Label×Bool) : M.splice.endpoint t=M.ends t := by
  apply Sum.inl.inj
  exact (M.splice.endpoint_mate t).symm.trans (M.spliceMate_outer t)

theorem reduce_splice : M.splice.reduce=M := by
  apply MarkedPairing.ext
  · apply Pairing.ext
    intro c
    change M.splice.reduceMate c=M.pairing.mate c
    by_cases h : ∃ t, M.ends t=c
    · obtain ⟨t,rfl⟩ := h
      calc
        M.splice.reduceMate (M.ends t)=M.splice.reduceMate (M.splice.endpoint t) :=
          congrArg M.splice.reduceMate (M.splice_endpoint t).symm
        _ = M.splice.endpoint (flip t) := M.splice.reduceMate_endpoint t
        _ = M.ends (flip t) := M.splice_endpoint (flip t)
        _ = M.pairing.mate (M.ends t) := (M.mate_endpoint t).symm
    · have hn : ¬∃ t, M.splice.endpoint t=c := by
        simpa only [M.splice_endpoint] using h
      exact M.splice.reduceMate_unmarked hn (M.spliceMate_core_unmarked h)
  · intro t
    exact M.splice_endpoint t

end MarkedPairing

theorem RegularSplice.splice_reduce {Core Label : Type*} (R : RegularSplice Core Label) :
    R.reduce.splice=R := by
  apply RegularSplice.ext
  apply Pairing.ext
  intro s
  cases s with
  | inl c =>
    by_cases h : ∃ t, R.endpoint t=c
    · obtain ⟨t,rfl⟩ := h
      change R.reduce.spliceMate (.inl (R.endpoint t))=R.pairing.mate (.inl (R.endpoint t))
      rw [R.core_endpoint]
      exact R.reduce.spliceMate_core_endpoint t
    · obtain ⟨d,hd⟩ := R.core_partner c h
      change R.reduce.spliceMate (.inl c)=R.pairing.mate (.inl c)
      rw [R.reduce.spliceMate_core_unmarked h]
      change Sum.inl (R.reduceMate c)=R.pairing.mate (.inl c)
      rw [R.reduceMate_unmarked h hd,hd]
  | inr p =>
    rcases p with ⟨i,k⟩
    fin_cases k
    · change R.reduce.spliceMate (outer (i,false))=R.pairing.mate (outer (i,false))
      rw [R.reduce.spliceMate_outer,R.endpoint_mate]
      rfl
    · change R.reduce.spliceMate (outer (i,true))=R.pairing.mate (outer (i,true))
      rw [R.reduce.spliceMate_outer,R.endpoint_mate]
      rfl
    · change R.reduce.spliceMate (.inr (i,2))=R.pairing.mate (.inr (i,2))
      rw [R.reduce.spliceMate_two,R.pendant]
    · change R.reduce.spliceMate (.inr (i,3))=R.pairing.mate (.inr (i,3))
      rw [R.reduce.spliceMate_three,R.pendant_back]

/-- An actual equivalence, with both inverse identities proved above. -/
noncomputable def regularSpliceEquiv (Core Label : Type*) :
    RegularSplice Core Label ≃ MarkedPairing Core Label where
  toFun := RegularSplice.reduce
  invFun := MarkedPairing.splice
  left_inv := RegularSplice.splice_reduce
  right_inv := MarkedPairing.reduce_splice

theorem regular_splice_bijection (Core Label : Type*) :
    Nonempty (RegularSplice Core Label ≃ MarkedPairing Core Label) :=
  ⟨regularSpliceEquiv Core Label⟩

/-- Relabelling core stubs preserves the full marking data. -/
def MarkedPairing.transport {Core Other Label : Type*}
    (M : MarkedPairing Core Label) (e : Core≃Other) : MarkedPairing Other Label where
  pairing := M.pairing.transport e
  ends := M.ends.trans e.toEmbedding
  paired i := by
    change e (M.pairing.mate (e.symm (e (M.ends (i,false)))))=e (M.ends (i,true))
    rw [Equiv.symm_apply_apply,M.paired]

def markedPairingCongr {Core Other Label : Type*} (e : Core≃Other) :
    MarkedPairing Core Label ≃ MarkedPairing Other Label where
  toFun M := M.transport e
  invFun M := M.transport e.symm
  left_inv M := by
    apply MarkedPairing.ext
    · exact M.pairing.transport_symm e
    · intro t
      exact e.symm_apply_apply (M.ends t)
  right_inv M := by
    apply MarkedPairing.ext
    · exact M.pairing.transport_symm_first e
    · intro t
      exact e.apply_symm_apply (M.ends t)

end TwoCard
