module
public import Ambiguity

@[expose] public section
namespace NetworkDistances
open Finset Port
variable {V W : Type}

abbrev Paths (G:SimpleGraph V) (s t:V) := {l : List V // Route G s l t}

def lefts : List (V⊕W) → List V := List.filterMap (Sum.elim some (fun _=>none))
def rights : List (V⊕W) → List W := List.filterMap (Sum.elim (fun _=>none) some)

theorem unpair_left (a:List V) (b:List W) (v:W) :
    lefts (a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr) = a := by
  simp [lefts,List.filterMap_map,Function.comp_def]

theorem unpair_right (a:List V) (b:List W) (v:W) :
    rights (a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr) = v::b := by
  simp [rights,List.filterMap_map,Function.comp_def]

/-- A bijection of individual paths, retaining all multiplicities. -/
noncomputable def path_product (G:SimpleGraph V) (H:SimpleGraph W) (s u : V) (v t:W) :
    Paths G s u × Paths H v t ≃ Paths (bridge G H u v) (.inl s) (.inr t) := by
  let pack := fun p : Paths G s u × Paths H v t =>
    (⟨p.1.val.map Sum.inl ++ Sum.inr v :: p.2.val.map Sum.inr, cross_join p.1.property p.2.property⟩ :
      Paths (bridge G H u v) (.inl s) (.inr t))
  apply Equiv.ofBijective pack
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have e := congrArg Subtype.val eq
    change a.val.map Sum.inl ++ Sum.inr v :: b.val.map Sum.inr =
      c.val.map Sum.inl ++ Sum.inr v :: d.val.map Sum.inr at e
    have l := congrArg lefts e;have r := congrArg rights e
    simp only [unpair_left] at l
    simp only [unpair_right,List.cons.injEq,true_and] at r
    exact Prod.ext (Subtype.ext l) (Subtype.ext r)
  · rintro ⟨l,p⟩
    obtain ⟨a,b,rfl,pa,pb⟩:=cross_split p
    exact ⟨(⟨a,pa⟩,⟨b,pb⟩),rfl⟩

noncomputable def paths_inside (G:SimpleGraph V) (H:SimpleGraph W) (u:V) (v:W) (s t:V) :
    Paths G s t ≃ Paths (bridge G H u v) (.inl s) (.inl t) := by
  apply Equiv.ofBijective (fun p:Paths G s t=>⟨p.val.map Sum.inl,embed_left p.property⟩)
  constructor
  · intro a b eq; apply Subtype.ext
    exact List.map_injective_iff.mpr Sum.inl_injective (congrArg Subtype.val eq)
  · rintro ⟨l,p⟩;obtain ⟨a,rfl,r⟩:=inside_left p;exact ⟨⟨a,r⟩,rfl⟩

def accepts {X:Type} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    X → List X → X → Bool
  | s,[],t => decide (s=t)
  | s,x::l,t => decide (G.Adj s x) && decide (s ∉ x::l) && accepts G x l t

theorem accepts_route {X:Type} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (s t : X) (l : List X) : accepts G s l t=true ↔ Route G s l t := by
  induction l generalizing s with
  | nil =>
    simp only [accepts,decide_eq_true_eq]
    exact ⟨fun eq=>eq ▸ Route.nil _,fun r=>by cases r;rfl⟩
  | cons x l ih =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨⟨e,f⟩,r⟩=>.step e r f,fun p=>by cases p with | step e r f => exact ⟨⟨e,f⟩,r⟩⟩

def words4 : Fin 4 → List (Fin 5) := ![[0,4],[1,4],[0,3,1,4],[1,3,0,4]]
private def unitPath : Paths (⊥:SimpleGraph Unit) () () := ⟨[],.nil ()⟩

noncomputable def balanced_paths : Fin 4 ≃ Paths (localGraph .balanced) (portID left) (portID right) := by
  have ok : ∀i,accepts (localGraph .balanced) 2 (words4 i) 4=true := by decide +kernel
  apply Equiv.ofBijective (fun i:Fin 4 => ⟨words4 i,(accepts_route ..).mp (ok i)⟩)
  constructor
  · have distinct : ∀ i j, words4 i = words4 j → i=j := by decide +kernel
    intro i j eq; exact distinct i j (congrArg Subtype.val eq)
  · rintro ⟨l,p⟩
    have nd := p.nodup.length_le_card
    simp only [Fintype.card_fin,List.length_cons] at nd
    have finite : ∀ (k:Fin 5) (f:Fin k.val→Fin 5),
        accepts (localGraph .balanced) 2 (List.ofFn f) 4=true → ∃ i, words4 i=List.ofFn f := by decide +kernel
    have a := finite ⟨l.length,by omega⟩ l.get
    simp only [List.ofFn_get] at a
    obtain ⟨i,eq⟩ := a ((accepts_route ..).mpr p)
    exact ⟨i,Subtype.ext eq⟩

def uniform : (n:ℕ) → Word n | 0 => () | n+1 => (.balanced,uniform n)

private theorem one_empty : Nat.card (Paths (⊥:SimpleGraph Unit) () ())=1 := by
  have all (p:Paths (⊥:SimpleGraph Unit) () ()) : p=unitPath := by
    obtain ⟨l,r⟩ := p; cases r with
    | nil => rfl
    | step e _ _ => exact e.elim
  have bij : Function.Bijective (fun _ : Unit=>unitPath) :=
    ⟨fun a b _=>Subsingleton.elim _ _,fun p=>⟨(),(all p).symm⟩⟩
  simpa using (Nat.card_congr (Equiv.ofBijective _ bij)).symm

theorem path_count_chain (n:ℕ) :
    Nat.card (Paths (chain n (uniform n)) (entry n) (vertex n (terminal n)))=4^n := by
  induction n with
  | zero => exact one_empty
  | succ n ih =>
    have mult := (Nat.card_congr (path_product (piece .balanced) (chain n (uniform n))
      (pin left) (pin right) (entry n) (vertex n (terminal n)))).symm
    have primitive := (Nat.card_congr (paths_inside (localGraph .balanced) (⊥:SimpleGraph Unit)
      (portID bud) () (portID left) (portID right))).symm
    change Nat.card (Paths (piece .balanced) (pin left) (pin right)) =
      Nat.card (Paths (localGraph .balanced) (portID left) (portID right)) at primitive
    have four := (Nat.card_congr balanced_paths).symm
    change Nat.card (Paths (bridge (piece .balanced) (chain n (uniform n)) (pin right) (entry n)) (.inl (pin left)) (.inr (vertex n (terminal n))))=_
    rw [mult,Nat.card_prod,primitive,four,Nat.card_fin,ih,pow_succ,Nat.mul_comm]

theorem path_count (n:ℕ) :
    Nat.card (Paths (graph n (uniform n)) (label n none) (label n (some (terminal n))))=4^n := by
  have mult := (Nat.card_congr (path_product (⊥:SimpleGraph Unit) (chain n (uniform n))
    () () (entry n) (vertex n (terminal n)))).symm
  change Nat.card (Paths (bridge _ _ _ _) (.inl ()) (.inr _))=_
  rw [mult,Nat.card_prod,one_empty,path_count_chain,one_mul]

theorem balanced_support :
    spectrum (piece .balanced) (pin left) (pin right) = ({2,4}:Set ℕ) := by
  unfold piece pin;rw [spectrum_inside_left,enumerate_spectrum]
  have check : lengths (localGraph .balanced) 4 univ (portID left) (portID right)={2,4} := by decide +kernel
  change (↑(lengths (localGraph .balanced) 4 univ _ _):Set ℕ)=_
  simp [check]

private theorem support_chain (n:ℕ) (k:ℕ) :
    k∈spectrum (chain n (uniform n)) (entry n) (vertex n (terminal n)) ↔ ∃ j≤n,k=3*n+2*j := by
  induction n generalizing k with
  | zero =>
    change k∈spectrum (⊥:SimpleGraph Unit) () () ↔ _
    rw [spectrum_self];simp
  | succ n ih =>
    change k∈spectrum (bridge (piece .balanced) (chain n (uniform n)) (pin right) (entry n)) (.inl (pin left)) (.inr (vertex n (terminal n))) ↔ _
    rw [spectrum_bridge,balanced_support]
    constructor
    · rintro ⟨v,hv,z,hz,rfl⟩
      obtain ⟨j,small,rfl⟩ := (ih z).mp hz; rcases hv with rfl|one
      · exact ⟨j,by omega,by omega⟩
      · have e : v=4 := one;subst v;exact ⟨j+1,by omega,by omega⟩
    · rintro ⟨j,small,rfl⟩
      by_cases zero:j=0
      · exact ⟨2,by simp,3*n,(ih _).mpr ⟨0,by omega,by omega⟩,by omega⟩
      · exact ⟨4,by simp,3*n+2*(j-1),(ih _).mpr ⟨j-1,by omega,rfl⟩,by omega⟩

theorem equally_spaced (n k : ℕ) :
    k∈spectrum (graph n (uniform n)) (label n none) (label n (some (terminal n))) ↔
    ∃ j≤n,k=3*n+1+2*j := by
  change k∈spectrum (bridge _ _ _ _) (.inl ()) (.inr (vertex n (terminal n))) ↔ _
  rw [spectrum_bridge,spectrum_self];constructor
  · rintro ⟨a,ha,b,hb,rfl⟩;obtain rfl := Set.mem_singleton_iff.mp ha
    obtain ⟨j,small,rfl⟩ := (support_chain n b).mp hb
    exact ⟨j,small,by omega⟩
  · rintro ⟨j,small,rfl⟩
    exact ⟨0,rfl,_,(support_chain n _).mpr ⟨j,small,rfl⟩,by omega⟩

end NetworkDistances
