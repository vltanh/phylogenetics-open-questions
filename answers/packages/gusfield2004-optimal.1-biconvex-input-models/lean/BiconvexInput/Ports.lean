module

public import BiconvexInput.PortDefs
public import BiconvexInput.Stair

@[expose] public section
namespace BiconvexInput

theorem ports_disjoint {k : ℕ} (column : Bool) :
    Function.Injective (fun t : Fin k × Fin 4 => point t.1 column t.2) := by
  rintro ⟨i,h⟩ ⟨j,u⟩ e
  dsimp only [point] at e
  apply Prod.ext <;> apply Fin.ext <;> dsimp
  all_goals cases column <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e <;>
    split_ifs at e <;> omega

theorem point_bounds {k : ℕ} (i : Fin k) (column : Bool) (h : Fin 4) :
    point i column h < 24*k := by
  unfold point
  split_ifs <;> omega

theorem padding_bounds {k : ℕ} (column : Bool) (h : Fin 4) (j : Fin k) :
    pad column h j < 24*k := by
  unfold pad
  split_ifs <;> omega

theorem padding_disjoint {k : ℕ} (i j : Fin k) (s t : Bool) (u v : Fin 4) :
    pad s u j ≠ point i t v := by
  unfold pad point
  split_ifs <;> omega

theorem front_injective {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (b : Bool) :
    Function.Injective (front i s h b) := by
  rintro (_|j) (_|u) e
  · rfl
  · exact False.elim (padding_disjoint i u s (!s) h _ e.symm)
  · exact False.elim (padding_disjoint i j s (!s) h _ e)
  · congr 1
    apply Fin.ext
    dsimp only [front,pad] at e
    split_ifs at e <;> omega

theorem padding_near {k : ℕ} (i j : Fin k) (s : Bool) (h : Fin 4) :
    near (stairL k) (stairR k) s (point i s h) (pad s h j) := by
  cases s <;> fin_cases h <;>
    simp [near,stairL,stairR,pad,point] <;> split_ifs <;> omega

theorem switch_difference {k : ℕ} (i : Fin k) (x y : ℕ) :
    (near (stairL k) (stairR k) false x y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) false x y ↔
      ∃ h, x = point i false h ∧ y = point i true h) ∧
    (near (shiftL k i.val) (shiftR k i.val) false x y ∧
        ¬ near (stairL k) (stairR k) false x y ↔
      ∃ h, x = point i false h ∧ y = point i true (h+1)) := by
  obtain ⟨a,b,c,d,_⟩ := switch_rows i
  by_cases ea : x = 8*k+4*i.val
  · subst x
    simp [near,shiftL,shiftR,stairR,Fin.exists_fin_succ,point,a]
    omega
  by_cases eb : x = 8*k+4*i.val+2
  · subst x
    simp [near,shiftL,shiftR,stairR,Fin.exists_fin_succ,point,b]
    split_ifs <;> omega
  by_cases ec : x = 16*k+4*i.val
  · subst x
    simp [near,shiftL,shiftR,stairR,Fin.exists_fin_succ,point,c]
    omega
  by_cases ed : x = 16*k+4*i.val+1
  · subst x
    simp [near,shiftL,shiftR,stairR,Fin.exists_fin_succ,point,d]
    split_ifs
    omega
  simp [near,shiftL,shiftR,Fin.exists_fin_succ,point,ea,eb,ec,ed]

end BiconvexInput
