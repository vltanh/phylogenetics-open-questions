module
public import SmallDuplication.Side

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

lemma IsBinaryTree.other (g : IsBinaryTree G) (k : G.adjacent u q) (d : p ≠ q) :
    Side G u p q :=
  (side_self G u p).step k (by have := g.ne k; grind)

lemma IsBinaryTree.port_unique (g : IsBinaryTree G)
    (e : G.adjacent u p) (k : G.adjacent u q)
    (h : Side G p u x) (i : Side G q u x) : p = q := by
  by_contra d
  have d : p ≠ q := d
  exact g.excl (g.rev e) h (g.nested (g.rev k) (g.rev e)
    (g.other e d.symm) (g.other k d) i)

lemma IsBinaryTree.port (g : IsBinaryTree G) (h : u ≠ x) :
    ∃ p, G.adjacent u p ∧ Side G p u x := by
  obtain ⟨l,w,_⟩ := g.2.2.1 u x
  have r : u = x ∨ ∃ p, G.adjacent u p ∧ Side G p u x := by
    refine w.chain (fun i => u = i ∨ ∃ p, G.adjacent u p ∧ Side G p u i) (.inl rfl) ?_
    intro i j e k
    by_cases t : u = j
    · exact .inl t
    rcases k with rfl|⟨p,d,s⟩
    · exact .inr ⟨j,e,side_self _ _ _⟩
    · exact .inr ⟨p,d,s.step e (by
        rintro (⟨_,rfl⟩|⟨rfl,_⟩)
        · exact t rfl
        · exact g.away (g.rev d) s)⟩
  exact r.resolve_left h

lemma IsBinaryTree.inner (g : IsBinaryTree G) (e : G.adjacent u p)
    (k : G.adjacent u q) (d : p ≠ q) (h : Side G q u x) : Side G u p x :=
  g.nested (g.rev k) (g.rev e) (g.other e d.symm) (g.other k d) h

def neighbours (G : GeneTree v n) (u : Fin v) :=
  Finset.univ.filter (G.adjacent u)

@[simp] lemma mem_neighbours : p ∈ neighbours G u ↔ G.adjacent u p := by
  simp [neighbours]

lemma IsBinaryTree.degree (g : IsBinaryTree G) (u : Fin v) :
    (neighbours G u).card = if (G.label u).isSome then 1 else 3 := g.2.2.2 u

lemma IsBinaryTree.branch (g : IsBinaryTree G) (e : G.adjacent u p)
    (k : G.adjacent u q) (d : p ≠ q) : G.label u = none := by
  have hs : ({p,q} : Finset (Fin v)) ⊆ neighbours G u := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_neighbours]; grind
  have hc := Finset.card_le_card hs
  rw [g.degree] at hc
  cases z : G.label u with
  | none => rfl
  | some x => simp [z,d] at hc

lemma IsBinaryTree.exhaust (g : IsBinaryTree G)
    (e : G.adjacent u p) (k : G.adjacent u q) (l : G.adjacent u z)
    (d : p ≠ q) (f : p ≠ z) (i : q ≠ z) (m : G.adjacent u x) :
    x = p ∨ x = q ∨ x = z := by
  have hs : ({p,q,z} : Finset (Fin v)) ⊆ neighbours G u := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_neighbours]; grind
  have eq := Finset.eq_of_subset_of_card_le hs (by simp [g.degree, g.branch e k d,d,f,i])
  simpa [← eq] using (mem_neighbours.mpr m)

lemma IsBinaryTree.leaf_single (g : IsBinaryTree G) (e : G.adjacent u p)
    (ht : G.label u ≠ none) (h : Side G u p x) : u = x := by
  by_contra d
  obtain ⟨q,k,z⟩ := g.port d
  have n : p ≠ q := by rintro rfl; exact g.excl e h z
  exact ht (g.branch e k n)

lemma IsBinaryTree.split (g : IsBinaryTree G) (e : G.adjacent u p)
    (h : Side G u p x) (d : u ≠ x) :
    ∃ a, G.adjacent u a ∧ p ≠ a ∧ Side G a u x := by
  obtain ⟨a,k,z⟩ := g.port d
  exact ⟨a,k,fun t => g.excl e h (t.symm ▸ z),z⟩

end SmallDuplication
