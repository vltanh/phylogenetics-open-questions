module
public import NetworkClass

@[expose] public section
namespace NetworkDistances
open Finset Port
variable {V W : Type}

/-- Degree certified by the complete finite neighbor set. -/
def HasDegree (G : SimpleGraph V) (s:V) (n:ℕ) :=
  ∃ A:Finset V, (∀ x, x∈A ↔ G.Adj s x) ∧ A.card=n

theorem degree_left {G : SimpleGraph V} {H : SimpleGraph W} (u:V) (v:W) {x:V} {k}
    (deg : HasDegree G x k) :
    by classical exact HasDegree (bridge G H u v) (.inl x) (if x=u then k+1 else k) := by
  classical
  obtain ⟨A,mem,card⟩ := deg
  let B := A.image (Sum.inl : V→V⊕W)
  have cnt : B.card=k := (card_image_of_injective _ Sum.inl_injective).trans card
  by_cases eq:x=u
  · simp only [eq,↓reduceIte]
    refine ⟨insert (.inr v) B,?_,?_⟩
    · rintro (a|b)
      · change _ ↔ G.Adj u a
        simpa [B] using eq ▸ mem a
      · change _ ↔ u=u ∧ b=v;simp [B]
    · rw [card_insert_of_notMem (by simp [B]),cnt]
  · simp only [eq,↓reduceIte]
    refine ⟨B,?_,cnt⟩
    rintro (a|b)
    · change _ ↔ G.Adj x a;simpa [B] using mem a
    · change _ ↔ x=u ∧ b=v;simp [B,eq]

theorem degree_right {G : SimpleGraph V} {H : SimpleGraph W} (u:V) (v:W) {x:W} {k}
    (deg : HasDegree H x k) :
    by classical exact HasDegree (bridge G H u v) (.inr x) (if x=v then k+1 else k) := by
  classical
  obtain ⟨A,mem,card⟩ := deg
  let B := A.image (Sum.inr : W→V⊕W)
  have cnt : B.card=k := (card_image_of_injective _ Sum.inr_injective).trans card
  by_cases eq:x=v
  · simp only [eq,↓reduceIte]
    refine ⟨insert (.inl u) B,?_,?_⟩
    · rintro (a|b)
      · change _ ↔ v=v ∧ a=u;simp [B]
      · change _ ↔ H.Adj v b;simpa [B] using eq ▸ mem b
    · rw [card_insert_of_notMem (by simp [B]),cnt]
  · simp only [eq,↓reduceIte]
    refine ⟨B,?_,cnt⟩
    rintro (a|b)
    · change _ ↔ x=v ∧ a=u;simp [B,eq]
    · change _ ↔ H.Adj x b;simpa [B] using mem b

theorem terminal_degree : HasDegree (⊥:SimpleGraph Unit) () 0 :=
  ⟨∅,by simp,by simp⟩

private theorem primitive_degree (c : Shape) (x:Fin 5) :
    HasDegree (localGraph c) x (if x.val<2 then 3 else 2) := by
  have cert : ∀ (c:Shape) (x:Fin 5),
    (univ.filter (fun y=>(localGraph c).Adj x y)).card = (if x.val<2 then 3 else 2) := by decide +kernel
  exact ⟨_,by simp,cert c x⟩

private theorem piece_degree (c:Shape) (x:PieceV) :
    HasDegree (piece c) x (if x=budTip then 1 else if x=pin left ∨ x=pin right then 2 else 3) := by
  cases x with
  | inl x =>
    have step := degree_left (H:=(⊥:SimpleGraph Unit)) (portID bud) () (primitive_degree c x)
    have eq : ∀ i:Fin 5, (if i=portID bud then (if i.val<2 then 3 else 2)+1 else if i.val<2 then 3 else 2) =
      (if (Sum.inl i:PieceV)=budTip then 1 else if Sum.inl i=pin left ∨ Sum.inl i=pin right then 2 else 3) := by decide +kernel
    rw [←eq x]; by_cases h:x=portID bud <;> simpa only [piece,h,↓reduceIte] using step
  | inr x =>
    cases x
    simpa [piece,budTip] using degree_right (G:=localGraph c) (portID bud) () terminal_degree

def isTip : (n:ℕ) → Sites n → Bool
  | 0,_ => true
  | _+1,.inl p => decide (p=budTip)
  | n+1,.inr p => isTip n p

theorem tip_labels (n:ℕ) (x:Sites n) : isTip n x=true ↔ ∃i,vertex n i=x := by
  induction n with
  | zero => cases x;exact ⟨fun _ => ⟨(),rfl⟩,fun _ => rfl⟩
  | succ n ih =>
    cases x with
    | inl p =>
      constructor
      · intro h
        have eq : p=budTip := of_decide_eq_true h
        exact ⟨none,eq ▸ rfl⟩
      · rintro ⟨(_|j),eq⟩
        · have := Sum.inl.inj eq;simpa [this] using (show isTip (n+1) (Sum.inl budTip)=true by simp [isTip])
        · cases eq
    | inr p =>
      constructor
      · intro h;obtain ⟨j,rfl⟩ := (ih p).mp h;exact ⟨some j,rfl⟩
      · rintro ⟨(_|j),eq⟩
        · cases eq
        · exact (ih p).mpr ⟨j,Sum.inr.inj eq⟩

theorem vertex_injective (n:ℕ) : Function.Injective (vertex n) := by
  induction n with
  | zero => rintro ⟨⟩ ⟨⟩ _;rfl
  | succ n ih =>
    rintro (_|i) (_|j) eq
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (ih (Sum.inr.inj eq))

theorem label_injective (n:ℕ) : Function.Injective (label n) := by
  rintro (_|i) (_|j) eq
  · rfl
  · cases eq
  · cases eq
  · exact congrArg some (vertex_injective n (Sum.inr.inj eq))

/-- The exposed entry of a partial chain is missing precisely one incident edge. -/
theorem chain_degree (n:ℕ) (w:Word n) (x:Sites n) :
    ∃ k, HasDegree (chain n w) x k ∧
      (by classical exact k+(if x=entry n then 1 else 0) = if isTip n x then 1 else 3) := by
  classical
  induction n with
  | zero => cases x; exact ⟨0,terminal_degree,by split_ifs <;> first | rfl | contradiction⟩
  | succ n ih =>
    cases x with
    | inl a =>
      have h := degree_left (H:=chain n w.2) (pin right) (entry n) (piece_degree w.1 a)
      refine ⟨_,h,?_⟩
      simp only [show entry (n+1)=Sum.inl (pin left) from rfl,isTip,decide_eq_true_eq]
      have distinct : pin left ≠ pin right := by decide
      have tipL : budTip ≠ pin left := by decide
      have tipR : budTip ≠ pin right := by decide
      split_ifs <;> grind
    | inr a =>
      obtain ⟨k,hk,deg⟩ := ih w.2 a
      refine ⟨_,degree_right (G:=piece w.1) (pin right) (entry n) hk,?_⟩
      simp only [show entry (n+1)=Sum.inl (pin left) from rfl,isTip]
      by_cases eq:a=entry n <;> by_cases tax:isTip n a=true <;> simp_all

/-- Exactly the labelled vertices have degree one. Every other vertex has degree three. -/
theorem binary_graph (n) (w:Word n) (x:Unit ⊕ Sites n) :
    by classical exact HasDegree (graph n w) x (if ∃ i,label n i=x then 1 else 3) := by
  classical
  cases x with
  | inl x => cases x
             have ex : ∃ i,label n i=Sum.inl () := ⟨none,rfl⟩
             simpa [ex,graph] using degree_left (H:=chain n w) () (entry n) terminal_degree
  | inr x =>
    have equiv : (∃i,label n i=Sum.inr x) ↔ isTip n x=true := by
      rw [tip_labels];constructor
      · rintro ⟨(_|j),eq⟩
        · cases eq
        · exact ⟨j,Sum.inr.inj eq⟩
      · rintro ⟨j,eq⟩;exact ⟨some j,congrArg Sum.inr eq⟩
    obtain ⟨k,deg,eq⟩ := chain_degree n w x
    have h := degree_right (G:=(⊥:SimpleGraph Unit)) () (entry n) deg
    change HasDegree (bridge _ _ _ _) (.inr x) _
    convert h using 1
    simp only [equiv]
    split_ifs at * <;> omega

end NetworkDistances
