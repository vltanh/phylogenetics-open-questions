module

public import SparseMasn

@[expose] public section

open Finset SparseMasn
open scoped BigOperators Classical

namespace SparseMasnChallenge

section



theorem grammar_exists {n v : ℕ} (N : Network n v)
    (valid : N.Valid) (level : N.LevelOne) :
    ∃ G : Grammar n v, G.Represents N := by
  exact SparseMasn.grammar_exists N valid level

end

section



theorem recurrence_exact {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (_levelN : N.LevelOne) (_levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (score : State v → State w → ℕ)
    (fixed : ∀ u z, score u z = recurrence G H score u z) :
    ∀ u z, (∃ tree, Optimal G H u z tree ∧ score u z = tree.leafCount) ∧
      (0 < score u z ↔ CommonLabel G H u z) := by
  exact SparseMasn.recurrence_exact N M validN validM _levelN _levelM G H hG hH score fixed

end

section



theorem sparse_evaluation :
    ∃ C : ℕ, ∀ {n v w : ℕ} (N : Network n v) (M : Network n w),
      N.Valid → M.Valid → N.LevelOne → M.LevelOne →
      ∃ (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) (tree : Tree n),
        G.Represents N ∧ H.Represents M ∧ P.Correct G H ∧
        Optimal G H (N.root, false) (M.root, false) tree ∧
        P.value (N.root, false) (M.root, false) = tree.leafCount ∧
        P.charges G H ≤ C * (n + supportSize G H) ∧
        P.storage ≤ C * (n + supportSize G H) := by
  exact SparseMasn.sparse_evaluation

end

section



theorem height_bound {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (h₁ h₂ : ℕ) (shortN : N.HeightAtMost h₁) (shortM : M.HeightAtMost h₂) :
    supportSize G H ≤ 16 * n * (h₁ + 1) * (h₂ + 1) := by
  exact SparseMasn.height_bound N M validN validM levelN levelM G H hG hH h₁ h₂ shortN shortM

end

section

variable {n v w : ℕ} {N : Network n v}

theorem strict_convention (N : Network n v) (valid : N.Valid) (level : N.LevelOne) :
    N.BlockLevelOne := by
  exact SparseMasn.strict_convention N valid level

end

section

variable {n v w : ℕ} {N : Network n v}

theorem gall_structure (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) :
    v ≤ 4 * n ∧
    (∀ x k, #(N.layer x k) ≤ 2) ∧
    (∀ h, N.Hybrid h → ∃ l m, N.Gall (N.owner h) h l m) ∧
    (∀ s h l m, N.Gall s h l m → s = N.owner h ∧
      N.rank h = N.rank s + l.length + m.length + 1 ∧
      (∀ x, N.ArmTarget x h ↔ x ∈ l ∨ x ∈ m)) ∧
    (∀ x h g, N.ArmTarget x h → N.ArmTarget x g → h = g) ∧
    (∀ s h l m t g r q x, N.Gall s h l m → N.Gall t g r q →
      Network.On s l m x → Network.On t r q x → h = g) := by
  exact SparseMasn.gall_structure N valid level

end

section

variable {n v w : ℕ} {N : Network n v}

theorem grammar_code (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) :
    N.states.Represents N ∧
    (∀ u, (N.states.descend u).Nodup ∧ (N.states.descend u).length ≤ 4) ∧
    (∀ u, (N.states.join u).length ≤ 16) ∧
    (∀ u, #(univ.filter (fun a : State v => u ∈ N.states.descend a)) ≤ 4) ∧
    (∀ u i, N.states.Edge u i ↔ N.Live u ∧ N.Live i ∧ N.Edge u.1 i.1 ∧
      (u.2 = true → ∀ h, N.ArmTarget u.1 h →
        i.1 ≠ h ∧ (N.ArmTarget i.1 h → i.2 = true))) ∧
    (∀ u i j, (i,j) ∈ N.states.join u ↔ N.states.Edge u i ∧ N.states.Edge u j ∧
      i.1 ≠ j.1 ∧ (N.Split u.1 → i.2 = true ∨ j.2 = true)) := by
  exact SparseMasn.grammar_code N valid level

end

section

variable {n v w : ℕ} {N : Network n v}

theorem seed_bound (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne)
    (b : ℕ) (hb : 0 < b) :
    (∑ y, #(N.residue_set b y)) ≤ 4 * v ∧
    (∃ r < b, b * #(N.seeds b r) ≤ 4 * v) ∧
    (∀ r < b, ∀ B, N.seeds b r ⊆ B → ∀ y, #(N.nearby B y) ≤ 2 * b) := by
  exact SparseMasn.seed_bound N valid level b hb

end

section

variable {n v w : ℕ} {N : Network n v}

theorem separator (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) (b : ℕ)
    (hb : 0 < b) (S : Finset (Fin v)) :
    S ⊆ N.marks S ∧ #(N.marks S) ≤ 4 * #S ∧
    (∀ x y z, N.First (N.marks S) x y → N.First (N.marks S) x z → y = z) ∧
    ∃ B, N.Partition b B := by
  exact SparseMasn.separator N valid level b hb S

end

section

variable {n v w : ℕ} {N : Network n v}

theorem state_bounds (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) (b : ℕ)
    (B : Finset (Fin v)) (p : N.Partition b B) :
    Linear N.states B ∧ (∀ u, #(boundary N.states B u) ≤ 2) ∧
      ∀ i, #(localRows N.states B i) ≤ 4 * b := by
  exact SparseMasn.state_bounds N valid level b B p

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}

theorem boundary_rec (u : State v) :
    boundary G B u = if u.1 ∈ B then {u}
      else (G.descend u).toFinset.biUnion (boundary G B) := by
  exact SparseMasn.boundary_rec u

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}

theorem shortcut_exact (h : Best G H s) (cg : Closed G) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C) (p : Apart G B H C u z) :
    s u z = shortcut G B H C s u z := by
  exact SparseMasn.shortcut_exact h cg ch lg lh p

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}

theorem weight_zero (co : Closed G) (k : x ∉ boundary G B u) (f : State v → ℕ) :
    weight G B u x f = 0 := by
  exact SparseMasn.weight_zero co k f

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}

theorem weight_rec (u x : State v) (f : State v → ℕ) :
    weight G B u x f = if u.1 ∈ B then 0 else
      max ((adjacentSides G B u x).sup f)
        ((G.descend u).toFinset.sup (fun a => weight G B a x f)) := by
  exact SparseMasn.weight_rec u x f

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {t : State v → State w → ℕ}

theorem border_reads (cg : Closed G) (ch : Closed H)
    (agree : ∀ a c, Reaches G.Edge u a → Reaches H.Edge z c →
      Border B C a c → s a c = t a c) :
    shortcut G B H C s u z = shortcut G B H C t u z := by
  exact SparseMasn.border_reads cg ch agree

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {t : State v → State w → ℕ}

theorem masked_consistent (vn : N.Valid) (ng : G.Represents N) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C) :
    Consistent G B H C (masked G B H C) := by
  exact SparseMasn.masked_consistent vn ng ch lg lh

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {t : State v → State w → ℕ}

theorem compressed_exact (vn : N.Valid) (vm : M.Valid)
    (ng : G.Represents N) (mh : H.Represents M) (lg : Linear G B) (lh : Linear H C)
    (ok : Consistent G B H C s) : resolve G B H C s = optimum G H := by
  exact SparseMasn.compressed_exact vn vm ng mh lg lh ok

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {A : Sides v w} {R : Sides w v}

theorem side_table (vn : N.Valid) (ng : G.Represents N) (C : Finset (Fin w))
    (s : State v → State w → ℕ) (A : Sides v w) :
    Maintained G B C s A ↔
      ∀ u x z, z.1 ∈ C → A u x z = weight G B u x (fun a => s a z) := by
  exact SparseMasn.side_table vn ng C s A

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {A : Sides v w} {R : Sides w v}

theorem query_eq (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N) (mh : H.Represents M)
    (left : Maintained G B C s A) (right : Maintained H C B (fun z u => s u z) R) :
    query G B H C s A R = resolve G B H C s := by
  exact SparseMasn.query_eq vn vm ng mh left right

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}
variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}
variable {A : Sides v w} {R : Sides w v}

theorem fill_tables (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N) (mh : H.Represents M) :
    (∃ A R, Filled G B H C s A R) ↔ Consistent G B H C s := by
  exact SparseMasn.fill_tables vn vm ng mh

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}

theorem evaluation_cost (vn : N.Valid) (vm : M.Valid)
    (pn : N.Partition D B) (pm : M.Partition D C) :
    work N.states B M.states C ≤ v + w + 32 * n * D^2 + 12 * (w * #B + v * #C) := by
  exact SparseMasn.evaluation_cost vn vm pn pm

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}

theorem scaled_cost (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (pn : N.Partition D B) (pm : M.Partition D C) :
    D * work N.states B M.states C ≤ 40 * n * D^3 + 6144 * n^2 := by
  exact SparseMasn.scaled_cost vn vm ln lm pn pm

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}

theorem stride_limit (pos : 0 < n) :
    0 < stride n ∧ n ≤ stride n ^ 3 ∧ stride n ^ 3 ≤ 8*n := by
  exact SparseMasn.stride_limit pos

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}

theorem subquadratic_cost (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (pn : N.Partition (stride n) B) (pm : M.Partition (stride n) C) :
    work N.states B M.states C ^ 3 ≤ 6464^3 * n^5 := by
  exact SparseMasn.subquadratic_cost vn vm ln lm pn pm

end

section

variable {n v w : ℕ} {N : Network n v}
variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}
variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}

theorem subquadratic_agreement (N : Network n v) (M : Network n w)
    (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne) :
    ∃ B C, N.Partition (stride n) B ∧ M.Partition (stride n) C ∧
      Linear N.states B ∧ Linear M.states C ∧
      (∀ u, #(boundary N.states B u) ≤ 2) ∧ (∀ z, #(boundary M.states C z) ≤ 2) ∧
      work N.states B M.states C ^ 3 ≤ 6464^3 * n^5 ∧
      (∃ A R, Filled N.states B M.states C (masked N.states B M.states C) A R) ∧
      ∀ s A R, Filled N.states B M.states C s A R →
        Best N.states M.states (query N.states B M.states C s A R) ∧
        ∃ T, Agreement N M T ∧
          query N.states B M.states C s A R (N.root,false) (M.root,false) = T.leafCount := by
  exact SparseMasn.subquadratic_agreement N M vn vm ln lm

end

end SparseMasnChallenge
