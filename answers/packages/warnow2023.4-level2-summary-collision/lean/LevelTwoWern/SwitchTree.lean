module
public import LevelTwoWern.Live
public import LevelTwoWern.Degree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern.Switched
open Finset Relation
open scoped Classical

lemma contact_edge {N : Network} {h : History} {x y : ℕ}
    (e : ∃ c ∈ N.contacts, IsContactArc c h x y) :
    ContactAdj N x y ∧ Takes N h y := by
  obtain ⟨c,hc,⟨f,rfl⟩ | ⟨f,rfl⟩⟩ := e
  · exact ⟨.inl hc,(x,y),hc,.inl ⟨f,rfl⟩⟩
  · exact ⟨.inr hc,(y,x),hc,.inr ⟨f,rfl⟩⟩

lemma vertices {N : Network} (v : Valid N) {h : History} {x y : ℕ} (e : Switch N h x y) :
    x ∈ N.vertices ∧ y ∈ N.vertices.erase N.root := by
  rcases e with ⟨g,_⟩|c
  · have vg := vgen v g
    exact ⟨vg.1,mem_erase.mpr ⟨fun eq => v.2.2.2.2.2.1 x (eq ▸ g),vg.2.1⟩⟩
  · have uv := (adj_split v x y).mpr (.inr (contact_edge c).1)
    exact ⟨(mem_erase.mp uv.1).2,uv.2.1⟩

lemma parent {N : Network} (v : Valid N) {h : History} {x y z : ℕ}
    (e : Switch N h x y) (f : Switch N h z y) : x = z := by
  have vy := (vertices v e).2
  rcases e with ⟨g,b⟩|c <;> rcases f with ⟨k,d⟩|t
  · exact (v.2.2.2.2.2.2.1 y vy).unique g k
  · exact (b (contact_edge t).2).elim
  · exact (d (contact_edge c).2).elim
  · exact contact_unique v (x := y) (y := x) (z := z)
      (Or.symm (contact_edge c).1) (Or.symm (contact_edge t).1)

lemma parent_exists {N : Network} (v : Valid N) (h : History) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root) : ∃ y, Switch N h y x := by
  by_cases t : Takes N h x
  · obtain ⟨⟨a,b⟩,hc,⟨e,rfl⟩|⟨e,rfl⟩⟩ := t
    · exact ⟨a,.inr ⟨(a,x),hc,.inl ⟨e,rfl⟩⟩⟩
    · exact ⟨b,.inr ⟨(x,b),hc,.inr ⟨e,rfl⟩⟩⟩
  · obtain ⟨y,hy,_⟩ := v.2.2.2.2.2.2.1 x hx
    exact ⟨y,.inl ⟨hy,t⟩⟩

lemma rank {N : Network} (v : Valid N) (h : History) :
    ∃ r : ℕ → ℕ, ∀ x y, Switch N h x y → r x < r y := by
  obtain ⟨time,gen,con⟩ := v.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun u => 2 * time u + if Takes N h u then 1 else 0,?_⟩
  intro x y edge
  rcases edge with ⟨g,_⟩|c
  · have lt : time x < time y := gen (x,y) g
    dsimp only
    split_ifs <;> omega
  · have ty := (contact_edge c).2
    have info : time x = time y ∧ ¬ Takes N h x := by
      obtain ⟨u,hu,e⟩ := c
      have nx : ¬ Takes N h x := by
        rintro ⟨w,hw,t⟩
        have iu : Incident u x := by
          rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact .inl rfl
          · exact .inr rfl
        have iw : Incident w x := by
          rcases t with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact .inr rfl
          · exact .inl rfl
        have eq : u = w := by
          by_contra ne
          exact v.2.2.2.2.1 u hu w hw ne ⟨x,iu,iw⟩
        subst w
        have ne := (v.2.2.1 u (mem_union_right _ hu)).2.2
        rcases e with ⟨f,rfl⟩|⟨f,rfl⟩ <;> simp [Receives,f] at t
        · exact ne t
        · exact ne t.symm
      refine ⟨?_,nx⟩
      rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact con _ hu
      · exact (con _ hu).symm
    simp [info.1,info.2,ty]

lemma no_return {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h x y) : ¬ ReflTransGen (Switch N h) y x := by
  obtain ⟨r,inc⟩ := rank v h
  have mono {a b : ℕ} (p : ReflTransGen (Switch N h) a b) : r a ≤ r b := by
    induction p with
    | refl => exact le_rfl
    | tail _ edge ih => exact ih.trans (inc _ _ edge).le
  exact fun p => (inc _ _ e).not_ge (mono p)

lemma rooted {N : Network} (v : Valid N) (h : History) {x : ℕ} (hx : x ∈ N.vertices) :
    ReflTransGen (Switch N h) N.root x := by
  obtain ⟨r,inc⟩ := rank v h
  have go (k : ℕ) (u : ℕ) (hu : u ∈ N.vertices) (hk : r u < k) :
      ReflTransGen (Switch N h) N.root u := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      by_cases he : u = N.root
      · subst u
        exact .refl
      obtain ⟨w,e⟩ := parent_exists v h (mem_erase.mpr ⟨he,hu⟩)
      exact (ih w (vertices v e).1 (lt_of_lt_of_le (inc _ _ e) (Nat.lt_succ_iff.mp hk))).tail e
  exact go _ _ hx (Nat.lt_succ_self _)

lemma constant {N : Network} (v : Valid N) (h : History) (f : ℕ → Bool)
    (he : ∀ x y, Switch N h x y → f x = f y) {x : ℕ} (hx : x ∈ N.vertices) :
    f N.root = f x := by
  have p := rooted v h hx
  clear hx
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (he _ _ e)

lemma directed {N : Network} (v : Valid N) {h : History} {f : ℕ → Bool}
    (cut : OneCut (Switch N h) f) {x y z w : ℕ} (e : Switch N h x y) (d : Switch N h z w)
    (k : f x ≠ f y) (l : f z ≠ f w) : x = z ∧ y = w := by
  rcases cut _ _ _ _ e d k l with forward | ⟨rfl,rfl⟩
  · exact forward
  · exact (no_return v e (.single d)).elim

lemma descend_step {N : Network} (v : Valid N) {h : History} {x y z : ℕ}
    (e : Switch N h y z) (ne : z ≠ x) :
    ReflTransGen (Switch N h) x z ↔ ReflTransGen (Switch N h) x y := by
  refine ⟨fun p => ?_,fun p => p.tail e⟩
  obtain ⟨u,path,last⟩ := p.cases_tail.resolve_left ne
  exact parent v last e ▸ path

lemma paint {N : Network} (v : Valid N) (h : History) (u : ℕ) (t : Bool) :
    OneCut (Switch N h) (fun y => if ReflTransGen (Switch N h) u y then t else !t) := by
  let f (y : ℕ) := if ReflTransGen (Switch N h) u y then t else !t
  have change {x y : ℕ} (e : Switch N h x y) (diff : f x ≠ f y) : y = u := by
    by_contra ne
    exact diff (by simp only [f,descend_step v e ne])
  intro x y z w e d k l
  have eq := (change e k).trans (change d l).symm
  subst w
  exact .inl ⟨parent v e d,rfl⟩

lemma cut_side {N : Network} (v : Valid N) {h : History} {f : ℕ → Bool}
    (cut : OneCut (Switch N h) f) {u w : ℕ} (e : Switch N h u w) (diff : f u ≠ f w)
    {x : ℕ} (hx : x ∈ N.vertices) :
    f x ≠ f N.root ↔ ReflTransGen (Switch N h) w x := by
  have path := rooted v h hx
  clear hx
  induction path with
  | refl =>
    constructor
    · exact fun ne => (ne rfl).elim
    · intro p
      exact (no_return v e (p.trans (rooted v h (vertices v e).1))).elim
  | @tail a b _ edge ih =>
    by_cases change : f a = f b
    · have ne : b ≠ w := by
        rintro rfl
        exact diff ((congrArg f (parent v e edge)).trans change)
      rw [← change,descend_step v edge ne]
      exact ih
    · obtain ⟨rfl,rfl⟩ := directed v cut e edge diff change
      have same := not_ne_iff.mp (mt ih.mp (no_return v e))
      rw [← same]
      exact iff_of_true diff.symm .refl

end LevelTwoWern.Switched
