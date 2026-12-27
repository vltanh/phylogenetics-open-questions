module
public import FlipProjection

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [Fintype X] {h r:ℕ}

def cell (u : Four (Fin h)) : Vote (Position h r) :=
  ⟨fun i=>Sum.inl (i,at4 u i),by intro i j e; exact congrArg Prod.fst (Sum.inl.inj e)⟩

def labels (e : X≃Position h r) (u : Four (Fin h)) : Vote X := (cell u).trans e.symm.toEmbedding
def kinds (e : X≃Position h r) (q : Vote X) := tup4 (fun i=>tag (e (q i)))
def bits (e : X≃Position h r) (q : Vote X) (s : Four (Signs h)) := tup4 (fun i=>signAt s (e (q i)))

omit [DecidableEq X] [Fintype X] in
theorem card_sup (q : Vote X) : (support q).card=4 := by simp [support]

def entry (B : Complete X) (e : X≃Position h r) (u : Four (Fin h)) : Vote X :=
  (B.total (support (labels e u)) (card_sup _)).choose

theorem entry_mem (B : Complete X) (e : X≃Position h r) (u : Four (Fin h)) :
    entry B e u∈B.rows := (B.total _ (card_sup (labels e u))).choose_spec.1

theorem entry_sup (B : Complete X) (e : X≃Position h r) (u : Four (Fin h)) :
    support (entry B e u)=support (labels e u) := (B.total _ (card_sup (labels e u))).choose_spec.2

omit [DecidableEq X] [Fintype X] in
private theorem in_sup (q : Vote X) (i : Fin 4) : q i∈support q := mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem entry_inj (B : Complete X) (e : X≃Position h r) : Function.Injective (entry B e) := by
  intro u v eq
  have he := (entry_sup B e u).symm.trans ((congrArg support eq).trans (entry_sup B e v))
  have coord (i : Fin 4) : at4 u i=at4 v i := by
    obtain ⟨j,_,hj⟩ := mem_map.mp (he ▸ in_sup (labels e u) i : labels e u i∈support (labels e v))
    have hz : (j,at4 v j)=(i,at4 u i) := Sum.inl.inj (e.symm.injective hj)
    have eqj : j=i := congrArg Prod.fst hz
    subst j
    exact (congrArg Prod.snd hz).symm
  exact congrArg tup4 (funext coord)

omit [DecidableEq X] [Fintype X] in
theorem reorder (p q : Vote X) (equ : support p=support q) :
    ∃σ : Equiv.Perm (Fin 4), ∀i,p i=q (σ i) := by
  have covered (i : Fin 4) : ∃j,q j=p i := by
    obtain ⟨j,_,hj⟩ := mem_map.mp (equ ▸ in_sup p i : p i∈support q)
    exact ⟨j,hj⟩
  let f i := (covered i).choose
  have hf i : q (f i)=p i := (covered i).choose_spec
  have inj : Function.Injective f := fun i j ej=>p.injective ((hf i).symm.trans ((congrArg q ej).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i=>(hf i).symm⟩

def asKind (i : Fin 4) : Kind := ⟨i.val,by omega⟩

private theorem trans_tags (k : Four Kind) (ht : transversal k=true) :
    ∀ a : Fin 4, ∃ i:Fin 4, at4 k i=asKind a := by
  have cert : ∀k:Four Kind,transversal k=true → ∀ a : Fin 4, ∃i:Fin 4,at4 k i=asKind a := by decide +kernel
  exact cert k ht

theorem transverse_entry (B : Complete X) (e : X≃Position h r) (q : Vote X)
    (hq:q∈B.rows) (ht:transversal (kinds e q)=true) :
    ∃u,entry B e u=q := by
  have ex (a : Fin 4) : ∃j,∃i : Fin 4,e (q i)=Sum.inl (a,j) := by
    obtain ⟨i,hi⟩ := trans_tags _ ht a
    simp only [kinds,at_tup] at hi
    cases hE : e (q i) with
    | inr z => rw [hE] at hi; unfold tag asKind at hi; have h' := congrArg Fin.val hi; simp at h'; omega
    | inl z =>
      rw [hE] at hi
      have eq : z.1=a := Fin.ext (congrArg (fun x:Kind=>x.val) hi)
      exact ⟨z.2,i,hE.trans (congrArg Sum.inl (Prod.ext eq rfl))⟩
  let u := tup4 (fun a=>(ex a).choose)
  have incl : support (labels e u) ⊆ support q := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨i,hi⟩ := (ex a).choose_spec
    apply mem_map.mpr
    refine ⟨i,mem_univ _,e.injective ?_⟩
    simpa [labels,cell,u] using hi
  have eq := Finset.eq_of_subset_of_card_le incl (by rw [card_sup,card_sup])
  exact ⟨u,B.unique (entry_mem B e u) hq ((entry_sup B e u).trans eq)⟩

private theorem trans_perm (p : Equiv.Perm (Fin 4)) : transversal (tup4 (fun i=>asKind (p i)))=true := by
  have cert : ∀ k : Four (Fin 4),distinct4 k=true → transversal (map4 asKind k)=true := by decide +kernel
  have nd : distinct4 (tup4 p)=true := by simp [distinct4,tup4]
  exact cert (tup4 p) nd

private theorem sign_perm (p : Equiv.Perm (Fin 4)) (x : Mask) :
    productSign (tup4 (fun i=>at4 x (p i)))=productSign x := by
  have formula (m : Mask) : productSign m=∏i:Fin 4,sgn (at4 m i) := by simp [productSign,Fin.prod_univ_four,at4,mul_assoc]
  simp only [formula,at_tup]
  exact Fintype.prod_equiv p _ _ (fun _=>rfl)

def spinProduct (u : Four (Fin h)) (s : Four (Signs h)) :=
  spin s.1 u.1 * spin s.2.1 u.2.1 * spin s.2.2.1 u.2.2.1 * spin s.2.2.2 u.2.2.2

theorem entry_sign (B:Complete X) (e:X≃Position h r) (u:Four (Fin h)) (s:Four (Signs h)) :
    transversal (kinds e (entry B e u))=true ∧
    (productSign (bits e (entry B e u) s) : ℝ)=spinProduct u s := by
  obtain ⟨σ,hσ⟩ := reorder _ _ (entry_sup B e u)
  have he (i : Fin 4) : e ((entry B e u) i)=Sum.inl (σ i,at4 u (σ i)) := by rw [hσ]; simp [labels,cell]
  let m := tup4 (fun i=>decide (at4 u i∈at4 s i))
  have hb : bits e (entry B e u) s=tup4 (fun i=>at4 m (σ i)) := by simp [bits,he,signAt,m]
  constructor
  · simpa [kinds,he,tag,asKind] using trans_perm σ
  · rw [hb,sign_perm]; simp only [m,tup4,productSign,spinProduct,spin,sgn,Int.cast_mul]
    dsimp [at4]
    by_cases a : u.1∈s.1 <;> by_cases b : u.2.1∈s.2.1 <;> by_cases c : u.2.2.1∈s.2.2.1 <;> by_cases d : u.2.2.2∈s.2.2.2 <;> norm_num [a,b,c,d]

end CompleteQuartets
