module
public import RMNetwork.Paths
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

open Relation

lemma ancestor (s : ReflTransGen A.Stem u v) : ReflTransGen A.edge u v := by
  induction s with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e.1

lemma trace (s : ReflTransGen A.Stem u v) (d : ReflTransGen A.edge a v) :
    ReflTransGen A.edge a u ∨ ReflTransGen A.Stem u a := by
  induction s with
  | refl => exact .inl d
  | @tail b c path e ih =>
    rcases d.cases_tail with rfl|⟨t,dt,et⟩
    · exact .inr (path.tail e)
    · rw [e.2 t et] at dt
      exact ih dt

lemma Sound.anchor [Fintype V] (h : A.Sound) (hu : A.live u) :
    ∃ x, A.used x ∧ ReflTransGen A.Stem u (A.tip x) := by
  let S := univ.filter (fun a => A.live a ∧ ReflTransGen A.Stem u a)
  obtain ⟨v,hv,maxv⟩ := S.exists_max_image A.rank ⟨u,mem_filter.mpr ⟨mem_univ _,hu,.refl⟩⟩
  obtain ⟨hv,d⟩ := (mem_filter.mp hv).2
  have last (w) (e : A.Stem v w) : False :=
    (h.order e.1).not_ge (maxv w (mem_filter.mpr ⟨mem_univ _,(h.closed e.1).2,d.tail e⟩))
  rcases h.shape hv with ⟨_,⟨x,hx,eq⟩,_⟩|⟨_,a,b,_,e⟩|⟨_,c,e,_⟩
  · exact ⟨x,hx,eq.symm ▸ d⟩
  · exact (last a e).elim
  · exact (last c e).elim

lemma off_join (h : A.Sound) (m : A.Merge a b v) (s : ReflTransGen A.Stem u w)
    (low : A.rank u < A.rank v) : ¬ReflTransGen A.edge v w := by
  intro d
  rcases trace s d with l|r
  · exact low.not_ge (h.weak l)
  · rcases r.cases_tail with eq|⟨c,_,e⟩
    · exact low.ne' (congrArg A.rank eq)
    · exact m.not_stem e

lemma Sound.other [Fintype V] (h : A.Sound) (m : A.Merge a b v) (e : A.edge v (A.tip y))
    (x : X) : ∃ z, A.used z ∧ z ≠ x ∧ z ≠ y := by
  have d := h.reach (h.closed m.left).2
  have dv := h.ne_root m.left
  have lr := h.before (h.closed m.left).2 dv
  have fork : A.Split A.root := by
    rcases h.shape h.root with l|s|⟨⟨t,_,f⟩,_⟩
    · rcases d.cases_head with eq|⟨c,ec,_⟩
      · exact (dv eq.symm).elim
      · exact (l.2.2 _ ec).elim
    · exact s
    · exact (h.source _ f.left).elim
  obtain ⟨_,c,t,f,_⟩ := fork
  obtain ⟨i,hi,si⟩ := h.anchor (h.closed f.left).2
  obtain ⟨j,hj,sj⟩ := h.anchor (h.closed f.right).2
  have apart {i : X} (s : ReflTransGen A.Stem A.root (A.tip i)) : i ≠ y := by
    intro eq
    subst i
    exact off_join h m s lr (.single e)
  have unique {u w : V} (eu : A.edge A.root u) (ew : A.edge A.root w)
      (path : ReflTransGen A.edge u w) : u = w := by
    rcases path.cases_tail with eq|⟨k,p,ek⟩
    · exact eq.symm
    · rw [(h.child ew).2 k ek] at p
      exact ((h.order eu).not_ge (h.weak p)).elim
  have diff : i ≠ j := by
    rintro rfl
    rcases trace si (ancestor sj) with lt|gt
    · exact f.1 (unique f.right f.left lt).symm
    · exact f.1 (unique f.left f.right (ancestor gt))
  by_cases eq : i = x
  · exact ⟨j,hj,eq ▸ diff.symm,apart (.head (h.child f.right) sj)⟩
  · exact ⟨i,hi,eq,apart (.head (h.child f.left) si)⟩

lemma anchor_dist (h : A.Sound) (s : ReflTransGen A.Stem u v) :
    ∃ k : ℕ, ∀ P, A.Pick P → ∀ a, A.live a →
      (a = u ∨ ¬ReflTransGen A.edge u a) →
      A.dist P v a = A.dist P u a + k := by
  induction s with
  | refl => exact ⟨0, fun _ _ _ _ _ => rfl⟩
  | @tail b c prev e ih =>
    obtain ⟨k,ih⟩ := ih
    refine ⟨k+1, fun P p a ha cond => ?_⟩
    have separate : ¬ReflTransGen A.edge c a := by
      intro d
      have ub := ancestor prev
      rcases cond with rfl|bad
      · exact (h.order e.1).not_ge (h.weak (d.trans ub))
      · exact bad ((ub.tail e.1).trans d)
    rw [peel h p (h.closed e.1).2 ha separate,p.stem h e,ih P p a ha cond, Nat.add_assoc]

variable {P Q : V → V}

private lemma separates [Fintype V] (h : A.Sound) (p : A.Pick P) (q : A.Pick Q)
    (m : A.Merge a b v) (pa : P v = a) (qb : Q v = b)
    (le : A.rank b ≤ A.rank a)
    (same : ∀ x y, A.used x → A.used y → A.length P x y = A.length Q x y) : False := by
  obtain ⟨la,lv⟩ := h.closed m.left
  have lb := (h.closed m.right).1
  obtain ⟨x,hx,sx⟩ := h.anchor lv
  obtain ⟨y,hy,sy⟩ := h.anchor la
  have ly := (h.tips hy).1
  obtain ⟨k,dk⟩ := anchor_dist h sx
  obtain ⟨l,dl⟩ := anchor_dist h sy
  have sep := off_join h m sy (h.order m.left)
  have away : ¬ReflTransGen A.edge a b := by
    intro d
    rcases d.cases_head with eq|⟨c,e,t⟩
    · exact m.1 eq
    · exact (lt_of_lt_of_le (h.order e) (h.weak t)).not_ge le
  have e := same x y hx hy
  rw [length,length,dk P p _ ly (.inr sep),dk Q q _ ly (.inr sep),
    peel h p lv ly sep,peel h q lv ly sep,pa,qb,
    symm h p la ly,symm h q lb ly,dl P p a la (.inl rfl),dl Q q b lb (.inr away),self] at e
  have ne := mt (zero_iff h q la lb).mp m.1
  omega

lemma distinguishes [Fintype V] (h : A.Sound) (p : A.Pick P) (q : A.Pick Q)
    (same : ∀ x y, A.used x → A.used y → A.length P x y = A.length Q x y)
    (v : V) (hv : A.live v) (ne : v ≠ A.root) : P v = Q v := by
  have ep := p v hv ne
  have eq := q v hv ne
  by_contra diff
  have bad (base : A.Base v) : False := diff ((h.stem ep base).2 _ eq).symm
  rcases h.shape hv with l|s|⟨⟨a,b,m⟩,_⟩
  · exact bad l.1
  · exact bad s.1
  have r : A.Merge (P v) (Q v) v := by
    rcases (m.2 _).mp ep with pa|pb <;> rcases (m.2 _).mp eq with qa|qb <;>
      first | exact (diff (pa.trans qa.symm)).elim | exact (diff (pb.trans qb.symm)).elim
            | rwa [pa,qb] | rw [pb,qa]; exact m.symm
  rcases le_total (A.rank (Q v)) (A.rank (P v)) with le|le
  · exact separates h p q r rfl rfl le same
  · exact separates h q p r.symm rfl rfl le fun i j hi hj => (same i j hi hj).symm

end Arbor
end RMNetwork
