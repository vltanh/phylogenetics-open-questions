module
public import ArityThreshold.Survive
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

def Witness {n : ℕ} (M : Net n) (v : Fin M.size) :=
  ∃ x y : Fin n, ∀ X : Finset (Fin n), x ∈ X → y ∈ X → Seen M X v

theorem branch_visible (m : Reduced M) (ax : Reach M.edge a (M.leaf x))
    (ay : Reach M.edge a (M.leaf y)) (int : ∀ i, M.leaf i ≠ a)
    (avoid : ∀ v, Hit M.edge a (M.leaf x) v → Hit M.edge a (M.leaf y) v → v = a) :
    Witness M a := by
  refine ⟨x,y,fun X hx hy t dom F h => ?_⟩
  have ta : Reach M.edge t a := by
    by_contra bad
    have aux (i) (hi : i ∈ X) : Hit M.edge a (M.leaf i) t :=
      ((dom i hi).split a).resolve_left (fun z => bad (z.bounds (m.fromRoot _)).2)
    exact bad ((avoid t (aux x hx) (aux y hy)).symm ▸ ReflTransGen.refl)
  have ne (i) (p : Reach M.edge a (M.leaf i)) : M.leaf i ≠ t := by
    intro e
    exact int i (e.trans (m.acy.anti ta (by rwa [← e])))
  refine survive (fun v => v = a) ?_ ?_ h _ rfl
  · rintro v rfl; exact hull_live ta ax hx (int x).symm
  intro G r tr l v hv i j _ vj _ out
  subst v
  have both (u) (hu : u ∈ X) (p : Reach M.edge a (M.leaf u)) : Hit M.edge a (M.leaf u) j :=
    tr.left (l _ rfl) (tip_stays m (ta.trans p) (ne u p) hu r) (int u).symm out
  exact vj (avoid _ (both _ hx ax) (both _ hy ay)).symm

theorem last_parents (m : Reduced M)
    (stop : Hit M.edge a (M.leaf x) b)
    (ne : b ≠ a) (ax : Reach M.edge a (M.leaf x))
    (first : ∀ v, v ≠ a → Hit M.edge a (M.leaf x) v → Reach M.edge b v)
    (start : ∃ p q, M.edge a p ∧ M.edge a q ∧ p ≠ q)
    (closed : ∀ v w, Reach M.edge a v → Reach M.edge v b → v ≠ b →
      M.edge v w → Reach M.edge w b) :
    ∃ p q, M.edge p b ∧ M.edge q b ∧ p ≠ q := by
  have ab := (stop.bounds ax).1
  obtain ⟨p,_,pb⟩ := ab.cases_tail.resolve_left ne
  by_contra! no
  have same (i) (e : M.edge i b) : i = p := by
    exact no i p e pb
  by_cases pa : p = a
  · subst p
    have uniq (i) (e : M.edge a i) : i = b := by
      have ib := closed a i .refl ab ne.symm e
      rcases ib.cases_tail with h|⟨j,ij,jb⟩
      · exact h.symm
      exact (m.acy.back e (by rwa [← same _ jb])).elim
    obtain ⟨i,j,ei,ej,d⟩ := start
    exact d ((uniq _ ei).trans (uniq _ ej).symm)
  have prev : Hit M.edge a b p := by
    intro f
    obtain ⟨i,_,e,d,_⟩ := f.2.2.cases_tail.resolve_left ne
    exact d (same _ e)
  exact m.acy.back pb (first p pa (prev.join stop))

theorem fork_seen (m : Reduced M) (start : ∃ p q, M.edge a p ∧ M.edge a q ∧ p ≠ q) :
    Witness M a := by
  obtain ⟨x,ax⟩ := m.below a
  have int := m.internal start.choose_spec.choose_spec.1
  obtain ⟨b,ne,hit,first⟩ := m.acy.earliest ax (int x).symm
  obtain ⟨ab,bx⟩ := hit.bounds ax
  by_cases every : ∀ y, Reach M.edge a (M.leaf y) → Hit M.edge a (M.leaf y) b
  · have closed : ∀ v w, Reach M.edge a v → Reach M.edge v b → v ≠ b →
        M.edge v w → Reach M.edge w b := by
      intro v w av vb ne e
      obtain ⟨y,wy⟩ := m.below w
      have f := free_right av (fun g => ne (m.acy.anti vb g))
      by_contra bad
      have wn : w ≠ b := by rintro rfl; exact bad .refl
      exact every y ((av.tail e).trans wy)
        ((f.join (free_edge e ne wn)).join (free_left wy bad))
    have stop := last_parents m hit ne ax first start closed
    obtain ⟨y,hy⟩ := m.root_pair x
    refine ⟨x,y,fun X hx hY t dom F h => ?_⟩
    obtain rfl := hy t (dom x hx) (dom y hY)
    obtain ⟨p,q,ep,eq,d⟩ := start
    exact interval_kept m ab ⟨p,q,ep,eq,d,closed _ _ .refl ab ne.symm ep,
      closed _ _ .refl ab ne.symm eq⟩ stop (fun v w av vb u _ => closed v w av vb u)
      hx bx (m.fromRoot a) ne.symm h .refl ab
  push Not at every
  obtain ⟨y,ay,skip⟩ := every
  refine branch_visible m ax ay int (fun v vx vy => ?_)
  by_contra va
  exact skip ((hit.before m.acy (first v va vx) (vx.bounds ax).2).join vy)

end ArityThreshold
