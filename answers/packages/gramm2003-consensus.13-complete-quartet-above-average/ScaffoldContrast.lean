module
public import ScaffoldData

@[expose] public section
namespace CompleteQuartets
open Finset

private def toggle (i : Fin 4) (g : Mask) : Mask :=
  tup4 (fun j=>if j=i then !at4 g j else at4 g j)

private theorem toggle_twice (i : Fin 4) (g : Mask) : toggle i (toggle i g)=g := by
  apply (congrArg tup4 (show at4 (toggle i (toggle i g))=at4 g from ?_))
  funext j; by_cases e:j=i <;> simp [toggle,e]

private def togglePerm (i : Fin 4) : Equiv.Perm Mask :=
  ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

private theorem toggle_parity (i : Fin 4) (g : Mask) : productSign (toggle i g) = -productSign g := by
  revert i g; decide +kernel

private theorem missing (k : Four Kind) (ht:transversal k=false) :
    ∃a:Fin 4,∀i:Fin 4,(at4 k i).val≠a.val := by
  revert k; decide +kernel

private theorem move_missing (a : Fin 4) (g:Mask) (t : Kind) (b : Bool) (hm:t.val≠a.val) :
    move (toggle a g) t b=move g t b := by
  unfold move toggle
  split
  · rename_i ht
    have hn : (⟨t.val,ht⟩:Fin 4)≠a := fun hh=>hm (congrArg Fin.val hh)
    simp [hn]
  · rfl

private theorem zero_missing (k:Four Kind) (b:Mask) (ht:transversal k=false) : projected k b=0 := by
  obtain ⟨a,ha⟩ := missing k ht
  have cg (g : Mask) : changed (toggle a g) k b=changed g k b := by
    unfold changed
    congr 1; funext i; rw [move_missing _ _ _ _ (ha i)]
  let term (g:Mask) := productSign g * contrast (changed g k b)
  have flip (g:Mask) : term ((togglePerm a) g) = -term g := by
    change productSign (toggle a g) * contrast (changed (toggle a g) k b)=_
    rw [toggle_parity,cg]; simp [term]
  have eq := Fintype.sum_equiv (togglePerm a) (fun g=> -term g) term (fun i=>(flip i).symm)
  simp only [sum_neg_distrib] at eq
  change ∑g,term g=0; omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem transCase (k:Four Kind) (ht:transversal k=true) (b:Mask) :
    projected k b=coeff k*productSign b := by
  have cert : ∀a b c d:Kind, transversal (a,b,c,d)=true → ∀v:Mask,
      projected (a,b,c,d) v=coeff (a,b,c,d)*productSign v := by
    intro a; fin_cases a <;> decide +kernel
  exact cert _ _ _ _ ht b

theorem projection_row (k : Four Kind) (b : Mask) :
    projected k b = if transversal k then coeff k*productSign b else 0 := by
  cases e:transversal k with
  | false => exact zero_missing k b e
  | true => exact transCase k e b

end CompleteQuartets
