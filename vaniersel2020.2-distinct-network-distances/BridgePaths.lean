module
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic

@[expose] public section
namespace NetworkDistances
variable {V W : Type*}

/-- A vertex-simple path, represented by the list of vertices after its first vertex. -/
inductive Route (G : SimpleGraph V) : V → List V → V → Prop
  | nil (v : V) : Route G v [] v
  | step {u v z : V} {l : List V} (edge : G.Adj u v) (tail : Route G v l z)
      (fresh : u ∉ v::l) : Route G u (v::l) z

theorem Route.nodup {G : SimpleGraph V} {s t l} (r : Route G s l t) : (s::l).Nodup := by
  induction r with
  | nil => simp
  | step _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

/-- Literal path-length support, with one occurrence of each length. -/
def spectrum (G : SimpleGraph V) (s t : V) : Set ℕ :=
  {k | ∃ l, Route G s l t ∧ l.length=k}

def bridge (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl a,.inl b => G.Adj a b
    | .inr a,.inr b => H.Adj a b
    | .inl a,.inr b => a=u ∧ b=v
    | .inr a,.inl b => a=v ∧ b=u
  symm.symm := by
    rintro (a|a) (b|b) e
    · exact G.adj_symm e
    · exact e.symm
    · exact e.symm
    · exact H.adj_symm e
  loopless.irrefl := by rintro (a|b); exact G.loopless.irrefl _; exact H.loopless.irrefl _

variable {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W}
local notation "J" => bridge G H u v

private theorem cross_visits {x y : V ⊕ W} {l} (p : Route J x l y) :
    (∀ a b, x=.inl a → y=.inr b → Sum.inl u ∈ x::l ∧ Sum.inr v ∈ x::l) ∧
    (∀ a b, x=.inr b → y=.inl a → Sum.inl u ∈ x::l ∧ Sum.inr v ∈ x::l) := by
  induction p with
  | nil => constructor <;> grind
  | @step s t z l edge tail fresh ih =>
    cases s with
    | inl s =>
      refine ⟨?_,by simp⟩
      rintro a b eq he
      cases t with
      | inl t =>
        obtain ⟨a,b⟩ := ih.1 t b rfl he
        exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩
      | inr t =>
        obtain ⟨rfl,rfl⟩ := (show s=u ∧ t=v from edge)
        simp
    | inr s =>
      refine ⟨by simp,?_⟩
      rintro a b eq he
      cases t with
      | inr t =>
        obtain ⟨a,b⟩ := ih.2 a t rfl he
        exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩
      | inl t =>
        obtain ⟨rfl,rfl⟩ := (show s=v ∧ t=u from edge)
        simp

theorem inside_left {s t : V} {l} (p : Route J (.inl s) l (.inl t)) :
    ∃ a, l = a.map Sum.inl ∧ Route G s a t := by
  induction l generalizing s with
  | nil => cases p; exact ⟨[],rfl,.nil _⟩
  | cons x xs ih =>
    cases p with
    | step edge tail fresh =>
      cases x with
      | inl x =>
        obtain ⟨a,rfl,pa⟩ := ih tail
        refine ⟨x::a,rfl,.step edge pa ?_⟩
        simpa using fresh
      | inr x =>
        obtain ⟨rfl,rfl⟩ := (show s=u ∧ x=v from edge)
        exact (fresh ((cross_visits tail).2 _ _ rfl rfl).1).elim

theorem inside_right {s t : W} {l} (p : Route J (.inr s) l (.inr t)) :
    ∃ a, l = a.map Sum.inr ∧ Route H s a t := by
  induction l generalizing s with
  | nil => cases p; exact ⟨[],rfl,.nil _⟩
  | cons x xs ih =>
    cases p with
    | step edge tail fresh =>
      cases x with
      | inr x =>
        obtain ⟨a,rfl,pa⟩ := ih tail
        refine ⟨x::a,rfl,.step edge pa ?_⟩
        simpa using fresh
      | inl x =>
        obtain ⟨rfl,rfl⟩ := (show s=v ∧ x=u from edge)
        exact (fresh ((cross_visits tail).1 _ _ rfl rfl).2).elim

theorem embed_left {s t : V} {l} (p : Route G s l t) : Route J (.inl s) (l.map Sum.inl) (.inl t) := by
  induction p with
  | nil => exact .nil _
  | step edge _ fresh ih => exact .step edge ih (by simpa using fresh)

theorem embed_right {s t : W} {l} (p : Route H s l t) : Route J (.inr s) (l.map Sum.inr) (.inr t) := by
  induction p with
  | nil => exact .nil _
  | step edge _ fresh ih => exact .step edge ih (by simpa using fresh)

theorem cross_split {s : V} {t : W} {l} (p : Route J (.inl s) l (.inr t)) :
    ∃ a b, l = a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr ∧ Route G s a u ∧ Route H v b t := by
  induction l generalizing s with
  | nil => cases p
  | cons x xs ih =>
    cases p with
    | step edge tail fresh =>
      cases x with
      | inl x =>
        obtain ⟨a,b,rfl,left,right⟩ := ih tail
        refine ⟨x::a,b,rfl,.step edge left ?_,right⟩
        simpa using fresh
      | inr x =>
        obtain ⟨rfl,rfl⟩ := (show s=u ∧ x=v from edge)
        obtain ⟨b,rfl,rb⟩ := inside_right tail
        exact ⟨[],b,rfl,.nil _,rb⟩

theorem cross_join {s : V} {t : W} {a b} (left : Route G s a u) (right : Route H v b t) :
    Route J (.inl s) (a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr) (.inr t) := by
  induction left with
  | nil => exact .step ⟨rfl,rfl⟩ (embed_right right) (by simp)
  | step edge _ fresh ih => exact .step edge ih (by simpa using fresh)

def series (A B : Set ℕ) : Set ℕ := {k | ∃ a∈A, ∃ b∈B, a+1+b=k}

theorem spectrum_inside_left (s t:V) : spectrum J (.inl s) (.inl t) = spectrum G s t := by
  ext k
  constructor <;> rintro ⟨l,p,h⟩
  · obtain ⟨a,rfl,pa⟩ := inside_left p
    exact ⟨a,pa,by simpa using h⟩
  · exact ⟨_,embed_left p,by simpa using h⟩

theorem spectrum_inside_right (s t:W) : spectrum J (.inr s) (.inr t) = spectrum H s t := by
  ext k
  constructor <;> rintro ⟨l,p,h⟩
  · obtain ⟨a,rfl,pa⟩ := inside_right p
    exact ⟨a,pa,by simpa using h⟩
  · exact ⟨_,embed_right p,by simpa using h⟩

/-- Crossing a bridge contributes one edge and one independent choice of path on each side. -/
theorem spectrum_bridge (s:V) (t:W) : spectrum J (.inl s) (.inr t) = series (spectrum G s u) (spectrum H v t) := by
  ext k
  constructor
  · rintro ⟨l,p,h⟩
    obtain ⟨a,b,rfl,pa,pb⟩ := cross_split p
    exact ⟨_,⟨a,pa,rfl⟩,_,⟨b,pb,rfl⟩,by simp at h;omega⟩
  · rintro ⟨_,⟨a,pa,rfl⟩,_,⟨b,pb,rfl⟩,rfl⟩
    exact ⟨_,cross_join pa pb,by simp;omega⟩

theorem walk_of_route {G : SimpleGraph V} {s t l} (r : Route G s l t) :
    ∃ w:G.Walk s t, w.support=s::l ∧ w.IsPath := by
  induction r with
  | nil s => exact ⟨.nil,rfl,by simp⟩
  | step edge tail fresh ih =>
    obtain ⟨w,he,path⟩ := ih
    refine ⟨.cons edge w,by simp [he],?_⟩
    rw [SimpleGraph.Walk.isPath_def]
    simpa [he] using (Route.step edge tail fresh).nodup

theorem route_of_walk {G : SimpleGraph V} {s t} (w:G.Walk s t) (p:w.IsPath) :
    ∃ l, w.support=s::l ∧ Route G s l t := by
  induction w with
  | nil => exact ⟨[],rfl,.nil _⟩
  | cons e w ih =>
    rw [SimpleGraph.Walk.isPath_def] at p
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp p
    obtain ⟨l,eq,r⟩ := ih (w.isPath_def.mpr tail)
    exact ⟨_,by simp [eq],.step e r (eq ▸ fresh)⟩

theorem mem_spectrum {G : SimpleGraph V} {s t k} :
    k∈spectrum G s t ↔ ∃ w:G.Walk s t, w.IsPath ∧ w.length=k := by
  constructor
  · rintro ⟨l,r,rfl⟩
    obtain ⟨w,eq,path⟩ := walk_of_route r
    have len := w.length_support; rw [eq,List.length_cons] at len
    exact ⟨w,path,by omega⟩
  · rintro ⟨w,p,rfl⟩
    obtain ⟨l,eq,r⟩ := route_of_walk w p
    have len := w.length_support; rw [eq,List.length_cons] at len
    exact ⟨l,r,by omega⟩

theorem spectrum_comm (G : SimpleGraph V) (s t : V) : spectrum G s t=spectrum G t s := by
  have one (a b:V) : spectrum G a b ⊆ spectrum G b a := by
    intro k h; obtain ⟨w,p,rfl⟩ := mem_spectrum.mp h
    exact mem_spectrum.mpr ⟨w.reverse,w.isPath_reverse_iff.mpr p,by simp⟩
  exact Set.Subset.antisymm (one s t) (one t s)

theorem spectrum_self (G : SimpleGraph V) (s : V) : spectrum G s s={0} := by
  ext k
  constructor
  · intro h; obtain ⟨w,p,rfl⟩ := mem_spectrum.mp h
    cases (SimpleGraph.Walk.isPath_iff_nil.mp p)
    rfl
  · rintro rfl; exact ⟨[],.nil s,rfl⟩

inductive End where | low | high deriving DecidableEq, Fintype, Repr
def Extreme (d : End) (S : Set ℕ) (x : ℕ) :=
  x∈S ∧ ∀ y∈S, match d with | .low => x≤y | .high => y≤x

theorem extreme_series {d} {A B:Set ℕ} {a b} (ha : Extreme d A a) (hb : Extreme d B b) :
    Extreme d (series A B) (a+1+b) := by
  refine ⟨⟨a,ha.1,b,hb.1,rfl⟩,?_⟩
  rintro _ ⟨i,hi,j,hj,rfl⟩
  have l := ha.2 i hi; have r := hb.2 j hj
  cases d <;> omega

theorem extreme_unique {d S a b} (a' : Extreme d S a) (b' : Extreme d S b) : a=b := by
  have ab := a'.2 b b'.1; have ba := b'.2 a a'.1; cases d <;> omega

theorem extreme_self (d : End) (G : SimpleGraph V) (s : V) : Extreme d (spectrum G s s) 0 := by
  rw [spectrum_self]; constructor
  · simp
  · rintro y rfl;cases d <;> exact le_rfl

end NetworkDistances
