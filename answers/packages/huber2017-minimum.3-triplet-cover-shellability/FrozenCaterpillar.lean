module

public import TripletShelling
public import Caterpillar

@[expose] public section

namespace TripletShelling

open TripletStability

def Centered (E : ℕ → ℕ → Prop) (v : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1<v ∧ v<p.2 ∧ Triangle E p.1 v p.2

noncomputable def cords (m : ℕ) (E : ℕ → ℕ → Prop) : Finset (ℕ×ℕ) := by
  classical
  exact (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p => p.1<p.2 ∧ E p.1 p.2

@[simp] theorem mem_cords (m : ℕ) (E : ℕ → ℕ → Prop) (x y : ℕ) :
    (x,y) ∈ cords m E ↔ (x≤m ∧ y≤m) ∧ x<y ∧ E x y := by
  classical
  simp [cords]

/-- m is the largest leaf label. The spare vertices a,b,c specify successive
attachment anchors for the extension, starting with a. -/
structure Stage (m : ℕ) where
  E : ℕ → ℕ → Prop
  sym : ∀ x y, E x y → E y x
  irr : ∀ x, ¬ E x x
  bound : ∀ x y, E x y → x≤m ∧ y≤m
  df : DiamondFree E
  rows : ∀ v, 0<v → v<m → ∃! p, Centered E v p
  count : (cords m E).card = 3*(m-1)
  a : ℕ
  b : ℕ
  c : ℕ
  small : a<m ∧ b<m ∧ c<m
  distinct : a≠b ∧ a≠c ∧ b≠c
  independent : ¬E a b ∧ ¬E a c ∧ ¬E b c
  missing : ¬E m a
  far : ∀ x, E m x → E a x → False
  second : ¬E m b

def stay (m a x : ℕ) := x=m ∨ x=a ∨ x=m+1

theorem extension_count {m a : ℕ} (ha : a<m) (E : ℕ → ℕ → Prop)
    (bound : ∀ x y, E x y → x≤m ∧ y≤m) (miss : ¬E a m) :
    (cords (m+1) (adjoin E (stay m a))).card = (cords m E).card+3 := by
  classical
  have sets : cords (m+1) (adjoin E (stay m a)) =
    insert (a,m) (insert (a,m+1) (insert (m,m+1) (cords m E))) := by
    ext ⟨x,y⟩
    simp only [mem_cords,Finset.mem_insert,Prod.mk.injEq,adjoin,stay]
    by_cases e : E x y
    · have h := bound _ _ e
      simp [e]; omega
    · simp [e]; omega
  have n₁ : (a,m) ∉ cords m E := by simp [cords,miss]
  have n₂ : (a,m+1) ∉ cords m E := by simp [cords]
  have n₃ : (m,m+1) ∉ cords m E := by simp [cords]
  rw [sets]
  simp [ha.ne,n₁,n₂,n₃]

def Stage.extend {m : ℕ} (S : Stage m) : Stage (m+1) := by
  let K := stay m S.a
  let E' := adjoin S.E K
  have fresh (x : ℕ) : ¬ S.E (m+1) x := fun e => by have := (S.bound _ _ e).1; omega
  have rev (x y : ℕ) : S.E x y ↔ S.E y x := ⟨S.sym _ _,S.sym _ _⟩
  have small := S.small
  have diff := S.distinct
  have dis : ∀ x y, K x → K y → ¬S.E x y := by
    intro x y hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact S.irr _ | exact fresh _ | exact S.missing |
        exact fun e => S.missing (S.sym _ _ e) | exact fun e => fresh _ (S.sym _ _ e)
  have sep : ∀ x y, K x → K y → x≠y → ∀ u, S.E x u → S.E y u → False := by
    intro x y hx hy neq u ex ey
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (neq rfl).elim | exact fresh _ ex | exact fresh _ ey |
        exact S.far _ ex ey | exact S.far _ ey ex
  have tri (x y z : ℕ) (xy : x<y) (yz : y<z) :
      Triangle E' x y z ↔ Triangle S.E x y z ∨ (x=S.a ∧ y=m ∧ z=m+1) := by
    constructor
    · intro h
      rcases triangle_local S.sym sep h with old|⟨hx,hy,hz⟩
      · exact Or.inl old
      · right; unfold K stay at *; omega
    · rintro (⟨e₁,e₂,e₃⟩|⟨rfl,rfl,rfl⟩)
      · exact ⟨Or.inl e₁,Or.inl e₂,Or.inl e₃⟩
      · unfold Triangle E' adjoin K stay
        simp [xy.ne,(xy.trans yz).ne]
  have a₁ : ∀ x y, E' x y → x≤m+1 ∧ y≤m+1 := by
    rintro x y (old|⟨_,kx,ky⟩)
    · have := S.bound _ _ old; omega
    · unfold K stay at *; omega
  refine {
    E := E', sym := adjoin_symm S.sym K, irr := adjoin_irrefl S.irr K, bound := a₁
    df := diamond_adjoin S.sym S.irr S.df dis sep (by unfold K stay; omega)
    rows := ?_, count := ?_, a := S.b, b := S.c, c := S.a
    small := by omega, distinct := by omega, independent := ?_, missing := ?_, far := ?_, second := ?_ }
  · intro v pos lt
    by_cases last : v=m
    · subst v
      refine ⟨(S.a,m+1),⟨small.1,by omega,(tri _ _ _ small.1 (by omega)).mpr (Or.inr ⟨rfl,rfl,rfl⟩)⟩,?_⟩
      rintro ⟨x,y⟩ ⟨hx,hy,w⟩
      rcases (tri _ _ _ hx hy).mp w with old|eq
      · have := (S.bound _ _ old.2.2).2; omega
      · exact Prod.ext eq.1 eq.2.2
    · obtain ⟨p,hp,unique⟩ := S.rows v pos (by omega)
      refine ⟨p,⟨hp.1,hp.2.1,(tri _ _ _ hp.1 hp.2.1).mpr (Or.inl hp.2.2)⟩,?_⟩
      intro q hq
      apply unique q
      refine ⟨hq.1,hq.2.1,?_⟩
      exact ((tri _ _ _ hq.1 hq.2.1).mp hq.2.2).resolve_right (fun h => last h.2.1)
  · rw [show E' = adjoin S.E (stay m S.a) by rfl,extension_count small.1 S.E S.bound
        (fun e => S.missing (S.sym _ _ e)),S.count]
    omega
  · have ind := S.independent
    unfold E' adjoin K stay
    grind
  · unfold E' adjoin K stay
    grind
  · unfold E' adjoin K stay
    intro x hx hbx
    have zz := S.second
    have ii := S.independent.1
    grind
  · unfold E' adjoin K stay
    grind


/-- Row bit masks of the measured graph on the fourteen-leaf seed. -/
def seedMasks : List ℕ := [2310, 13697, 6345, 4372, 10664, 4752, 900, 1142, 603, 7520, 2690, 9749, 8750, 6162]
def seedEdge (x y : ℕ) : Prop := x<14 ∧ y<14 ∧ (seedMasks[x]?.getD 0).testBit y = true

instance (x y : ℕ) : Decidable (seedEdge x y) := by unfold seedEdge; infer_instance

def seedLeft : List ℕ := [0, 0, 0, 2, 3, 4, 2, 1, 6, 5, 9, 4, 1, 0]
def seedRight : List ℕ := [0, 8, 11, 12, 8, 7, 7, 10, 9, 12, 11, 13, 13, 0]

instance (x y z : ℕ) : Decidable (Triangle seedEdge x y z) := by unfold Triangle; infer_instance

theorem seed_table :
    (∀ x y : Fin 14, seedEdge x y → seedEdge y x) ∧
    (∀ x : Fin 14, ¬seedEdge x x) ∧
    (∀ x y a b : Fin 14, Triangle seedEdge x y a → Triangle seedEdge x y b → a=b) ∧
    (∀ x i y : Fin 14, x < i → i < y → Triangle seedEdge x i y →
      x.val = seedLeft[i.val]?.getD 0 ∧ y.val=seedRight[i.val]?.getD 0) ∧
    (∀ i : Fin 14, 0 < i.val → i.val<13 → let l := seedLeft[i.val]?.getD 0; let r := seedRight[i.val]?.getD 0
      l < i.val ∧ i.val<r ∧ Triangle seedEdge l i r) ∧
    (∀ x : Fin 14, seedEdge 13 x → seedEdge 6 x → False) := by decide +kernel

def seedPool := ((Finset.range 14) ×ˢ (Finset.range 14)).filter fun p => p.1<p.2 ∧ seedEdge p.1 p.2

theorem seed_count : seedPool.card=36 := by decide +kernel

def seed : Stage 13 := by
  obtain ⟨sy,ir,df,exactRow,witness,far⟩ := seed_table
  refine {
    E := seedEdge
    sym := fun x y h => sy ⟨x,h.1⟩ ⟨y,h.2.1⟩ h
    irr := fun x h => ir ⟨x,h.1⟩ h
    bound := fun _ _ h => ⟨by have := h.1; omega,by have := h.2.1; omega⟩
    df := ?_, rows := ?_, count := ?_, a := 6,b := 0,c := 3
    small := by decide,distinct := by decide,independent := by decide +kernel
    missing := by decide +kernel,second := by decide +kernel,far := ?_ }
  · intro x y a b hₐ hᵦ
    exact congrArg Fin.val (df ⟨x,hₐ.1.1⟩ ⟨y,hₐ.1.2.1⟩ ⟨a,hₐ.2.1.2.1⟩ ⟨b,hᵦ.2.1.2.1⟩ hₐ hᵦ)
  · intro i pos bound
    have h := witness ⟨i,by omega⟩ pos bound
    refine ⟨(seedLeft[i]?.getD 0,seedRight[i]?.getD 0),h,?_⟩
    rintro ⟨x,y⟩ ⟨hi,iy,tr⟩
    have matchRow := exactRow ⟨x,tr.1.1⟩ ⟨i,by omega⟩ ⟨y,tr.2.1.2.1⟩ hi iy tr
    exact Prod.ext matchRow.1 matchRow.2
  · have eq : cords 13 seedEdge=seedPool := by
      ext ⟨x,y⟩; simp [seedPool]; omega
    rw [eq]; exact seed_count
  · intro x h
    exact far ⟨x,h.2.1⟩ h

def allStages : (k : ℕ) → Stage (13+k)
  | 0 => seed
  | k+1 => (allStages k).extend

theorem spine_covered_of_rows {m : ℕ} (S : Stage m) (U : Finset ℕ)
    (member : ∀ x, x≤m → x∈U) (i k : ℕ) (start : 0 < i) (last : i+k=m) :
    Covered U S.E (Caterpillar.spine i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    obtain ⟨⟨a,b⟩,h,_⟩ := S.rows i start (by omega)
    have ab := h.2.2
    have limit := (S.bound _ _ ab.2.2).2
    refine ⟨⟨i, by simp [leaves], b, (Caterpillar.mem_spine _ _ _).mpr ⟨by have := h.2.1; omega,by omega⟩,
      a,member _ (by have := h.1; omega),?_,ab.2.2,ab.1,ab.2.1⟩,trivial,ih (i+1) (by omega) (by omega)⟩
    simp only [leaves,Finset.mem_union,Finset.mem_singleton,Caterpillar.mem_spine]
    have := h.1
    omega

/-- Each n≥14 has an actual n-leaf binary caterpillar carrying a sparse
3(n-2)-cord triplet cover with a missing cord and no possible first step. -/
theorem all_sizes (n : ℕ) (hn : 14≤n) :
    ∃ E : ℕ → ℕ → Prop,
      Proper (Caterpillar.tree (n-3)) ∧ (leaves (Caterpillar.tree (n-3))).card=n ∧
      Covered (leaves (Caterpillar.tree (n-3))) E (Caterpillar.spine 1 ((n-3)+1)) ∧
      (∀ v, 0<v → v<n-1 → ∃! p, Centered E v p) ∧
      (cords (n-1) E).card=3*(n-2) ∧
      (∃ x y, x<n ∧ y<n ∧ x≠y ∧ ¬E x y) ∧
      ∀ canSplit, ¬HasStep E canSplit := by
  have e : 13+(n-14)=n-1 := by omega
  let S : Stage (n-1) := e ▸ allStages (n-14)
  refine ⟨S.E,Caterpillar.proper_tree _,?_,?_,S.rows,?_,?_,no_step_for_any_tree S.E S.df⟩
  · rw [Caterpillar.count_tree]; omega
  · apply spine_covered_of_rows S
    · intro x hx; rw [Caterpillar.mem_tree]; omega
    · omega
    · omega
  · simpa only [show n-1-1=n-2 by omega] using S.count
  · refine ⟨n-1,S.a,by omega,?_,?_,S.missing⟩ <;> have := S.small.1 <;> omega

end TripletShelling
