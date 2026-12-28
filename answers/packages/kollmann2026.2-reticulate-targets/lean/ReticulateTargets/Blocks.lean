module

public import ReticulateTargets.Lengths

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {r s t : ℕ}

def fork (x a b : ℕ) : Network := ⟨x,{(x,a),(x,b)}⟩

def triangle (x s r a b : ℕ) : Network :=
  ⟨x,{(x,r),(x,s),(s,r),(s,a),(r,b)}⟩

def diamond (x s t r a b z : ℕ) : Network :=
  ⟨x,{(x,s),(x,t),(s,r),(t,r),(s,a),(t,b),(r,z)}⟩

def F := fork 0 1 2
def C := triangle 0 1 2 3 4
def D := diamond 0 1 2 3 4 5 6

lemma fork_nodes : (fork x a b).nodes = {x,a,b} := by
  ext; simp [fork,nodes];tauto

lemma triangle_nodes : (triangle x s r a b).nodes = {x,s,r,a,b} := by
  ext;simp [triangle,nodes];tauto

lemma diamond_nodes : (diamond x s t r a b z).nodes = {x,s,t,r,a,b,z} := by
  ext;simp [diamond,nodes];tauto

lemma perm_list (L : List ℕ) (h : L.Nodup) :
    ∃ σ : Perm, ∀ i, ∀ hi : i < L.length, σ i = L[i] := by
  obtain ⟨σ,p⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin L.length => i.val)
    L.get Fin.val_injective (List.nodup_iff_injective_get.mp h)
  exact ⟨σ,fun i hi => p ⟨i,hi⟩⟩

lemma fork_ren (h : [x,a,b].Nodup) :
    ∃ σ : Perm, σ 1 = a ∧ σ 2 = b ∧ F.ren σ = fork x a b := by
  obtain ⟨σ,p⟩ := perm_list _ h
  have h₀ := p 0 (by simp)
  have h₁ := p 1 (by simp)
  have h₂ := p 2 (by simp)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h₀ h₁ h₂
  exact ⟨_,h₁,h₂,by simp [F,fork,ren,act,h₀,h₁,h₂]⟩

lemma triangle_ren (h : [x,s,r,a,b].Nodup) :
    ∃ σ : Perm, σ 3 = a ∧ σ 4 = b ∧ C.ren σ = triangle x s r a b := by
  obtain ⟨σ,p⟩ := perm_list _ h
  have h₀ := p 0 (by simp)
  have h₁ := p 1 (by simp)
  have h₂ := p 2 (by simp)
  have h₃ := p 3 (by simp)
  have h₄ := p 4 (by simp)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h₀ h₁ h₂ h₃ h₄
  exact ⟨_,h₃,h₄,by simp [C,triangle,ren,act,h₀,h₁,h₂,h₃,h₄]⟩

lemma diamond_ren (h : [x,s,t,r,a,b,z].Nodup) :
    ∃ σ : Perm, σ 4 = a ∧ σ 5 = b ∧ σ 6 = z ∧
      D.ren σ = diamond x s t r a b z := by
  obtain ⟨σ,p⟩ := perm_list _ h
  have h₀ := p 0 (by simp)
  have h₁ := p 1 (by simp)
  have h₂ := p 2 (by simp)
  have h₃ := p 3 (by simp)
  have h₄ := p 4 (by simp)
  have h₅ := p 5 (by simp)
  have h₆ := p 6 (by simp)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨_,h₄,h₅,h₆,by simp [D,diamond,ren,act,h₀,h₁,h₂,h₃,h₄,h₅,h₆]⟩

lemma forward_binary (h₀ : N.inDegree N.root = 0)
    (h₁ : N.outDegree N.root = 2)
    (h₂ : ∀ e ∈ N.arcs, e.1 < e.2)
    (h₃ : ∀ v ∈ N.nodes, v ≠ N.root →
      (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
        (N.inDegree v = 2 ∧ N.outDegree v = 1)) : N.Binary := by
  refine ⟨h₀,Or.inl h₁,?_,h₃⟩
  have all {v w} (p : N.Before v w) : v < w := by
    induction p with
    | single e => exact h₂ _ e
    | tail _ f ih => exact ih.trans (h₂ _ f)
  exact fun v p => lt_irrefl v (all p)

lemma F_binary : F.Binary := by apply forward_binary <;> decide +kernel
lemma C_binary : C.Binary := by apply forward_binary <;> decide +kernel
lemma D_binary : D.Binary := by apply forward_binary <;> decide +kernel

lemma F_labels : F.leaves = {1,2} := by decide +kernel
lemma C_labels : C.leaves = {3,4} := by decide +kernel
lemma D_labels : D.leaves = {4,5,6} := by decide +kernel

end
end Network
end ReticulateTargets
