module

public import BinetCounts.Assemblies

@[expose] public section
namespace BinetCounts

open Finset

theorem smaller_frontier (x : ℕ) {t : BTree ℕ} {p : List Bool}
    (hp : p ∈ t.slots) (a : ℕ) :
    a ∈ (t.insertAt x p).frontier ↔ a = x ∨ a ∈ t.frontier := by
  have h := insertAt_frontier x t p hp
  have he := congrArg (fun s : Finset ℕ => a ∈ s) h
  simpa using he

theorem delete_largest (x : ℕ) (t : BTree ℕ) (ho : t.Ordered) (hn : t.frontier.Nodup)
    (hx : x ∈ t.frontier) (hm : ∀ a ∈ t.frontier, a ≤ x) :
    t = .leaf x ∨ ∃ (s : BTree ℕ) (p : List Bool), p ∈ s.slots ∧ s.Ordered ∧
      s.frontier.Nodup ∧ x ∉ s.frontier ∧ s.insertAt x p = t := by
  induction t with
  | leaf a =>
    have he : x = a := by simpa [BTree.frontier] using hx
    exact .inl (by rw [he])
  | fork l r il ir =>
    right
    simp only [BTree.frontier, List.mem_append] at hx hm
    rw [BTree.frontier,List.nodup_append'] at hn
    obtain ⟨hl,hr,hd⟩ := hn
    obtain ⟨hol,hor,m,hml,hmb⟩ := ho
    have hml' := List.mem_toFinset.mp hml
    obtain ⟨b,hb⟩ := frontier_nonempty r
    have hmx := (hmb b (List.mem_toFinset.mpr hb)).trans_le (hm b (.inr hb))
    rcases hx with hx | hx
    · rcases il hol hl hx (fun a ha => hm a (.inl ha)) with h | ⟨s,p,hp,hso,hsn,hsx,rfl⟩
      · subst l
        simp [BTree.frontier] at hml'
        omega
      · have hsub : ∀ a ∈ s.frontier, a ∈ (s.insertAt x p).frontier :=
          fun a ha => (smaller_frontier x hp a).mpr (.inr ha)
        refine ⟨.fork s r,false :: p,(left_mem_slots s r p).mpr hp,?_,?_,?_,rfl⟩
        · exact ⟨hso,hor,m,List.mem_toFinset.mpr
            (((smaller_frontier x hp m).mp hml').resolve_left hmx.ne),hmb⟩
        · exact List.nodup_append'.mpr ⟨hsn,hr,fun {a} ha => hd (hsub a ha)⟩
        · simp only [BTree.frontier,List.mem_append,not_or]
          exact ⟨hsx,hd hx⟩
    · rcases ir hor hr hx (fun a ha => hm a (.inr ha)) with h | ⟨s,p,hp,hso,hsn,hsx,rfl⟩
      · subst r
        exact ⟨l,[],nil_mem_slots l,hol,hl,hd.symm hx,by rw [BTree.insertAt]⟩
      · have hsub : ∀ a ∈ s.frontier, a ∈ (s.insertAt x p).frontier :=
          fun a ha => (smaller_frontier x hp a).mpr (.inr ha)
        refine ⟨.fork l s,true :: p,(right_mem_slots l s p).mpr hp,?_,?_,?_,rfl⟩
        · exact ⟨hol,hso,m,hml,fun a ha => hmb a
            (List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha)))⟩
        · exact List.nodup_append'.mpr ⟨hl,hsn,fun {a} ha hb => hd ha (hsub a hb)⟩
        · simp only [BTree.frontier,List.mem_append,not_or]
          exact ⟨hd.symm hx,hsx⟩

end BinetCounts
