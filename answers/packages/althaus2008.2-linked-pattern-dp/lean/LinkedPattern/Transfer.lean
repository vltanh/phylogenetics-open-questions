module

public import LinkedPattern.Method
public import LinkedPattern.Runs

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {α z : ℚ} {p q : List Bool} {a b : Bool} {L R : List Site} {M N : Transfer}
  {v : VectorCost}

def finish (a : Bool) : List Bool → Bool
  | [] => a
  | k :: p => finish k p

def segment (α : ℚ) (C : List Site) (a : Bool) (p : List Bool) : ℚ :=
  mutation C p + α * moves (some a) p

def values (α : ℚ) (C : List Site) (a b : Bool) : Set ℚ :=
  {z | ∃ p : List Bool, p.length = C.length ∧ finish a p = b ∧ z = segment α C a p}

def endpoints (α : ℚ) (C : List Site) (b : Bool) : Set ℚ :=
  {z | ∃ a, z ∈ values α C a b}

def Represents (α : ℚ) (C : List Site) (M : Transfer) :=
  ∀ a b, IsLeast (values α C a b) (M a b)

def Tracks (α : ℚ) (C : List Site) (v : VectorCost) :=
  ∀ b, IsLeast (endpoints α C b) (v b)

theorem finish_append (a : Bool) (p q : List Bool) :
    finish a (p ++ q) = finish (finish a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons k p ih => exact ih k

theorem moves_append (a : Bool) (p q : List Bool) :
    moves (some a) (p ++ q) = moves (some a) p + moves (some (finish a p)) q := by
  induction p generalizing a with
  | nil => simp [moves,finish]
  | cons k p ih =>
    rw [List.cons_append,moves,ih,moves,finish,add_assoc]

theorem segment_append (α : ℚ) (a : Bool) (q : List Bool) (e : p.length = L.length) :
    segment α (L ++ R) a (p ++ q) = segment α L a p + segment α R (finish a p) q := by
  simp only [segment,mutation_append e,moves_append,Nat.cast_add]
  ring

theorem values_append :
    z ∈ values α (L ++ R) a b ↔
      ∃ m x y, x ∈ values α L a m ∧ y ∈ values α R m b ∧ z = x + y := by
  constructor
  · rintro ⟨p,e,h,rfl⟩
    rw [List.length_append] at e
    have t : (p.take L.length).length = L.length := by simp [e]
    have d : (p.drop L.length).length = R.length := by simp [e]
    rw [←List.take_append_drop L.length p,finish_append] at h
    refine ⟨_,_,_,⟨_,t,rfl,rfl⟩,⟨_,d,h,rfl⟩,?_⟩
    rw [←segment_append α a _ t,List.take_append_drop]
  rintro ⟨m,x,y,⟨p,e,h,rfl⟩,⟨q,u,j,rfl⟩,rfl⟩
  refine ⟨p ++ q,by simp [e,u],by rw [finish_append,h,j],?_⟩
  rw [segment_append α a _ e,h]

theorem endpoint_append :
    z ∈ endpoints α (L ++ R) b ↔
      ∃ m x y, x ∈ endpoints α L m ∧ y ∈ values α R m b ∧ z = x + y := by
  constructor
  · rintro ⟨a,w⟩
    obtain ⟨m,x,y,u,k,rfl⟩ := values_append.mp w
    exact ⟨_,_,_,⟨a,u⟩,k,rfl⟩
  rintro ⟨m,x,y,⟨a,u⟩,k,rfl⟩
  exact ⟨a,values_append.mpr ⟨m,x,y,u,k,rfl⟩⟩

theorem combine_min {U : Bool → Set ℚ} {W : Set ℚ}
    (x : ∀ k, IsLeast (U k) (v k)) (y : Represents α R M)
    (eq : ∀ z, z ∈ W ↔ ∃ m u w, u ∈ U m ∧ w ∈ values α R m b ∧ z = u + w) :
    IsLeast W (advance v M b) := by
  constructor
  · apply (eq _).mpr
    unfold advance
    rcases le_total (v false + M false b) (v true + M true b) with u|w
    · exact ⟨_,_,_,(x false).1,(y false b).1,min_eq_left u⟩
    exact ⟨_,_,_,(x true).1,(y true b).1,min_eq_right w⟩
  intro z hz
  obtain ⟨m,u,w,a,h,rfl⟩ := (eq z).mp hz
  apply le_trans _ (add_le_add ((x m).2 a) ((y m b).2 h))
  cases m
  · exact min_le_left _ _
  exact min_le_right _ _

theorem product_correct (x : Represents α L M) (y : Represents α R N) :
    Represents α (L ++ R) (product M N) :=
  fun a _ => combine_min (x a) y (fun _ => values_append)

theorem advance_correct (x : Tracks α L v) (y : Represents α R N) :
    Tracks α (L ++ R) (advance v N) :=
  fun _ => combine_min x y (fun _ => endpoint_append)

theorem letter (α : ℚ) (x : Site) : Represents α [x] (siteTransfer α x) := by
  intro a b
  have e : siteTransfer α x a b = segment α [x] a [b] := by
    simp [siteTransfer,segment,mutation,moves,charge,apply_ite Nat.cast]
  refine ⟨⟨[b],rfl,rfl,e⟩,?_⟩
  rintro z ⟨p,l,h,rfl⟩
  have : p = [b] := by
    cases p with
    | nil => simp at l
    | cons k p => simp at l;subst p;change k = b at h;rw [h]
  rw [this,e]

theorem table_step (h : Represents α L M) (s : List Site) :
    Represents α (L ++ s) (s.foldl (fun v x => product v (siteTransfer α x)) M) := by
  induction s generalizing L M with
  | nil => rwa [List.append_nil]
  | cons x xs ih =>
    simpa only [List.append_assoc,List.singleton_append,List.foldl_cons] using
      ih (product_correct h (letter α x))

theorem table_correct (α : ℚ) (b : Block) : Represents α (b.1 :: b.2) (table α b) :=
  table_step (letter α b.1) b.2

theorem initial (α : ℚ) : Tracks α [] (fun _ => 0) := by
  intro b
  refine ⟨⟨b,[],rfl,rfl,by simp [segment,mutation,moves]⟩,?_⟩
  rintro z ⟨a,p,d,_,rfl⟩
  simp at d
  simp [d,segment,mutation,moves]

theorem fold_correct (h : Tracks α L v) (B : List Block) :
    Tracks α (L ++ blocksList B) (B.foldl (fun z b => advance z (table α b)) v) := by
  induction B generalizing L v with
  | nil => simpa [blocksList] using h
  | cons b u ih =>
    simpa only [blocksList,List.flatMap_cons,List.foldl_cons,List.append_assoc] using
      ih (advance_correct h (table_correct α b))

theorem initial_fee (hα : 0 ≤ α) (L : List Site) (p : List Bool) (a : Bool) :
    linkedScore α L p ≤ segment α L a p ∧
      linkedScore α L p = segment α L (p.headD false) p := by
  have h : moves none p ≤ moves (some a) p := by
    cases p <;> simp [moves,charge]
  have e : moves none p = moves (some (p.headD false)) p := by
    cases p <;> simp [moves,charge]
  simp only [linkedScore,segment,switchTerm,mutation,←moves_free,e] at *
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hα) _,trivial⟩

theorem scan_min (hα : 0 ≤ α) (B : List Block) :
    IsLeast (lengthCosts (linkedScore α (blocksList B)) (blocksList B).length) (scan α B) := by
  let v : VectorCost := B.foldl (fun z b => advance z (table α b)) (fun _ => 0)
  let C := blocksList B
  have h : Tracks α C v := fold_correct (initial α) B
  have best (p : List Bool) (d : p.length = C.length) :
      scan α B ≤ linkedScore α C p := by
    let a := p.headD false
    let k := finish a p
    have g := (h k).2 (show segment α C a p ∈ endpoints α C k from ⟨a,p,d,rfl,rfl⟩)
    rw [(initial_fee hα C p a).2]
    apply le_trans _ g
    change min (v false) (v true) ≤ v k
    cases k
    · exact min_le_left _ _
    exact min_le_right _ _
  have ex : ∃ k, scan α B = v k := by
    rcases le_total (v false) (v true) with u|w
    · exact ⟨false,min_eq_left u⟩
    exact ⟨true,min_eq_right w⟩
  obtain ⟨k,e⟩ := ex
  obtain ⟨a,p,d,_,q⟩ := (h k).1
  refine ⟨⟨p,d,le_antisymm (best p d) ((initial_fee hα C p a).1.trans_eq (e.trans q).symm)⟩,?_⟩
  rintro _ ⟨r,m,rfl⟩
  exact best r m

end
end LinkedPattern
