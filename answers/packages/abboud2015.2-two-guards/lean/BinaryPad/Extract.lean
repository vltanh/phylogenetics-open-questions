module
public import BinaryPad.Span
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter
variable {a B D : ℕ} {x y w : Word} {l : List Word}

theorem one_piece (z : w.length ≤ D) (h : x.Sublist (chunk a 0 B w)) :
    x.length ≤ B+D ∨
    ∃ u : Word, u.Sublist w ∧ (left :: (u ++ [right])).Sublist x ∧ x.length ≤ 2*B + u.length := by
  simp only [chunk,tape_zero,List.nil_append] at h
  obtain ⟨r,s,rfl,i,j⟩ := List.sublist_append_iff.mp h
  obtain ⟨p,u,rfl,g,l⟩ := List.sublist_append_iff.mp i
  obtain ⟨m,em,rfl⟩ := List.sublist_replicate_iff.mp g
  obtain ⟨n,en,rfl⟩ := List.sublist_replicate_iff.mp j
  have d := l.length_le
  by_cases f : m = 0 ∨ n = 0
  · left;simp;omega
  right
  have b : [left].Sublist (List.replicate m left) := by simp;omega
  have c : [right].Sublist (List.replicate n right) := by simp;omega
  exact ⟨u,l,(b.append_right u).append c,by simp;omega⟩

theorem extract (ok : ∀ w ∈ l, Clean w ∧ w.length ≤ D) (h : x.Sublist (row a 0 B l)) :
    ∃ ws : List Word, ∃ U : ℕ, U + ws.length = l.length ∧ (thin ws).Sublist x ∧
      (∀ u ∈ ws, Clean u ∧ u.length ≤ D ∧ fits l u) ∧
      x.length ≤ (B+D)*U + 2*B*ws.length + mass ws := by
  induction l generalizing x with
  | nil =>
    simp [row] at h
    subst x
    exact ⟨[],0,by simp [mass,thin]⟩
  | cons w l ih =>
    change x.Sublist (chunk a 0 B w ++ row a 0 B l) at h
    obtain ⟨z,y,rfl,p,q⟩ := List.sublist_append_iff.mp h
    obtain ⟨ws,U,e,s,v,b⟩ := ih (fun a g => ok a (by simp [g])) q
    have m (u : Word) (g : u ∈ ws) : Clean u ∧ u.length ≤ D ∧ fits (w::l) u := by
      obtain ⟨i,j,r,h',a'⟩ := v u g
      exact ⟨i,j,r,by simp [h'],a'⟩
    obtain ⟨c,d⟩ := ok w (by simp)
    rcases one_piece d p with r|⟨u,wit,j,f⟩
    · exact ⟨ws,U+1,by simp;omega,s.trans (List.sublist_append_right z y),m,by
        rw [List.length_append,mul_add,mul_one];omega⟩
    refine ⟨u::ws,U,by simp;omega,j.append s,?_,?_⟩
    · intro a g
      rcases List.mem_cons.mp g with rfl|h'
      · exact ⟨fun i g => c i (wit.subset g),wit.length_le.trans d,w,by simp,wit⟩
      exact m a h'
    simp only [mass,List.map_cons,List.sum_cons,List.length_append,List.length_cons,mul_add,
      mul_one] at b ⊢
    omega

end BinaryPad
