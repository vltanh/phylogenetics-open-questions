module

public import CommonLevelOne.GallDefs

@[expose] public section

namespace CommonLevelOne

namespace Tree

variable {α β : Type}

private theorem fringe_join (x y : Option (Tree α)) :
    fringe (joinOptional x y) = fringe x ++ fringe y := by
  cases x <;> cases y <;> simp [fringe,joinOptional,leaves]

private theorem fringe_side (a : List α) (t : Option (Tree α)) :
    fringe (side a leaf t) = a ++ fringe t := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change fringe (joinOptional (some (.leaf x)) (side a leaf t)) = _
    rw [fringe_join,ih]
    rfl

theorem gall_ports (a b : List α) (z : α) (bit : Bool) :
    ∃ t, gall a b z bit = some t ∧ t.leaves.Perm (a ++ b ++ [z]) := by
  have perm : (fringe (gall a b z bit)).Perm (a ++ b ++ [z]) := by
    unfold gall switched
    rw [fringe_join,fringe_side,fringe_side]
    cases bit <;> simp [fringe,leaves,List.append_assoc]
    apply List.Perm.append_left
    simpa using (show (z :: (b ++ [])).Perm (b ++ z :: []) from List.perm_middle.symm)
  cases eq : gall a b z bit with
  | none =>
    rw [eq] at perm
    have h := perm.length_eq
    simp [fringe] at h
  | some t =>
    rw [eq] at perm
    exact ⟨t,rfl,perm⟩

private theorem map_join (g : α → Tree β) (x y : Option (Tree α)) :
    (joinOptional x y).map (fun t => t.bind g) =
      joinOptional (x.map (fun t => t.bind g)) (y.map (fun t => t.bind g)) := by
  cases x <;> cases y <;> rfl

private theorem map_side (a : List α) (g : α → Tree β) (x : Option (Tree α)) :
    (side a leaf x).map (fun t => t.bind g) = side a g (x.map (fun t => t.bind g)) := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    change (joinOptional (some (.leaf u)) (side a leaf x)).map (fun t => t.bind g) = _
    rw [map_join,ih]
    rfl

theorem gall_bind (a b : List α) (z : α) (bit : Bool) (t : Tree α)
    (ht : gall a b z bit = some t) (g : α → Tree β) :
    switched a b z g bit = some (t.bind g) := by
  have eq := congrArg (Option.map (fun f : Tree α => f.bind g)) ht
  unfold gall switched at eq
  rw [map_join,map_side,map_side] at eq
  cases bit <;> exact eq

end Tree

namespace Network

variable {α V : Type} [DecidableEq α]

theorem gall_valid {k : Nat} (a b : List (Fin k)) (z : Fin k)
    (full : ∀ i, i ∈ a ++ b ++ [z]) (once : (a ++ b ++ [z]).Nodup)
    (v : V) (child : Fin k → Network α V) (valid : ∀ i, (child i).Valid)
    (disj : ∀ i j, i ≠ j → Disjoint (child i).labels (child j).labels) :
    ∃ f₀ f₁, Tree.gall a b z false = some f₀ ∧ Tree.gall a b z true = some f₁ ∧
      (node k v f₀ f₁ child).Valid := by
  obtain ⟨f₀,h₀,p₀⟩ := Tree.gall_ports a b z false
  obtain ⟨f₁,h₁,p₁⟩ := Tree.gall_ports a b z true
  exact ⟨f₀,f₁,h₀,h₁,fun i => p₀.mem_iff.mpr (full i),fun i => p₁.mem_iff.mpr (full i),
    p₀.nodup_iff.mpr once,p₁.nodup_iff.mpr once,valid,disj⟩

end Network

end CommonLevelOne
