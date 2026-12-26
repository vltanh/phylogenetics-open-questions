import MinSGTGap.Frontier

namespace MinSGTGap

theorem localCost_prefix (z p q : Path) : localCost (z ++ p) (z ++ q) = localCost p q := by
  have heq (p q : Path) : z ++ p = z ++ q ↔ p = q := by simp
  simp only [localCost,lcp_common,heq,List.length_append,Nat.cast_add]
  split_ifs <;> ring

variable {A : Type*} [DecidableEq A]

theorem lca_prefix (z : Path) (address : A → Path) (t : Tree A) :
    lca (fun a => z ++ address a) t = z ++ lca address t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp only [lca,ihl,ihr,lcp_common]

theorem dlCost_prefix (z : Path) (address : A → Path) (t : Tree A) :
    dlCost (fun a => z ++ address a) t = dlCost address t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp only [dlCost,ihl,ihr,lca_prefix,localCost_prefix]

theorem lca_map_cons (b : Bool) (t : Tree Path) :
    lca id (mapLeaves (fun p => b :: p) t) = b :: lca id t := by
  rw [lca_map]
  exact lca_prefix [b] id t

theorem dlCost_map_cons (b : Bool) (t : Tree Path) :
    dlCost id (mapLeaves (fun p => b :: p) t) = dlCost id t := by
  rw [dlCost_map]
  exact dlCost_prefix [b] id t

theorem dummyChain_profile (n : ℕ) :
    lca id (dummyChain n) = (if n = 0 then [true] else []) ∧
    dlCost id (dummyChain n) = (if n = 0 then 0 else 1) := by
  induction n with
  | zero => simp [dummyChain,lca,dlCost]
  | succ n ih =>
    simp only [dummyChain,lca,dlCost,lca_map_cons,dlCost_map_cons,ih.1,ih.2]
    by_cases hn : n = 0 <;> simp [hn,lcp,localCost]

/-- The fully sampled dummy block has no duplications and exactly the two
losses caused by omission of the two old-species descendant subtrees. -/
theorem dummyTree_profile (n : ℕ) :
    lca id (dummyTree n) = [] ∧ dlCost id (dummyTree n) = 2 := by
  have h := dummyChain_profile n
  simp only [dummyTree,lca,dlCost,lca_map_cons,dlCost_map_cons,h.1,h.2]
  by_cases hn : n = 0 <;> simp [hn,lcp,localCost]

theorem fullAddress_old (K : ℕ) (address : A → Path) :
    fullAddress K address ∘ Sum.inl = stretch K ∘ address := rfl

theorem fullAddress_dummy (K : ℕ) (address : A → Path) :
    fullAddress K address ∘ Sum.inr = id := rfl

/-- Exact cost of the concrete full-sampling supergene tree. K=n+1 is the
number of inserted species vertices per side; the constant three consists
of the two dummy-block losses and its joining duplication. -/
theorem completedTree_cost (n : ℕ) (address : A → Path) (t : Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) (hroot : lca address t = []) :
    dlCost (fullAddress (n+1) address) (completedTree n t) =
      3 + dlCost address t + ((n+1 : ℕ) : ℤ) * (frontier address t).length := by
  have hd := dummyTree_profile n
  simp only [completedTree,dlCost,lca_map,dlCost_map,fullAddress_old,fullAddress_dummy,
    hd.1,hd.2,lca_stretch,hroot,stretch]
  rw [stretch_frontier_cost (n+1) address t h hroot]
  simp [localCost,lcp]
  ring

theorem completedTree_side_cost (n : ℕ) (address : A → Path) (t : Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) (hroot : lca address t = []) :
    dlCost (fullAddress (n+1) address) (completedTree n t) =
      3 + dlCost address t + ((n+1 : ℕ) : ℤ) *
        ((sideFrontier address false t).length + (sideFrontier address true t).length) := by
  rw [completedTree_cost n address t h hroot]
  have hs := sideFrontier_sum address t h
  simpa only [Nat.cast_add] using
    congrArg (fun k : ℕ => 3 + dlCost address t + ((n+1 : ℕ) : ℤ) * k) hs.symm

end MinSGTGap
