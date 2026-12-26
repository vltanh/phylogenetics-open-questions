module
public import QuartetApprox.TreeWordInstallNode
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Fixed
open WordProgram MinCut.Word

def anchorAt (anchors : List Nat) (k : Nat) := (anchors[k]?).getD 0
def localAt (trees : List (Tree Nat)) (k : Nat) := (trees[k]?).getD (.tip 0)

theorem anchorAt_eq (anchors : List Nat) (k : Nat) (hk : k<anchors.length) : anchorAt anchors k=anchors[k] := by
  simp [anchorAt,List.getElem?_eq_getElem hk]
theorem localAt_eq (trees : List (Tree Nat)) (k : Nat) (hk : k<trees.length) : localAt trees k=trees[k] := by
  simp [localAt,List.getElem?_eq_getElem hk]

theorem mapped_split {α : Type} (xs : List α) (f : α → List Bool) (k : Nat) (hk : k<xs.length) :
    xs.map f=(xs.take k).map f++f xs[k]::(xs.drop (k+1)).map f := by
  have h : xs.take k++xs[k]::xs.drop (k+1)=xs := by
    rw [← List.drop_eq_getElem_cons hk,List.take_append_drop]
  exact (congrArg (List.map f) h).symm.trans (by simp only [List.map_append,List.map_cons])

theorem map_take_length {α : Type} (xs : List α) (f : α → List Bool) (k : Nat) (hk : k<xs.length) :
    ((xs.take k).map f).length=k := by simp only [List.length_map,List.length_take,Nat.min_eq_left (Nat.le_of_lt hk)]

theorem array_index_bound {α : Type} (xs : List α) (f : α → List Bool) (k S : Nat) (hk : k<xs.length)
    (size : (encodeWords (xs.map f)).length≤S) : k≤S := by
  have h := encodeWords_length_ge (xs.map f)
  simp only [List.length_map] at h
  omega

theorem fetch_runs {α : Type} (xs : List α) (f : α → List Bool) (k : Nat) (hk : k<xs.length)
    (which : Fin 2) (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file (Fetch.source which)=encodeWords (xs.map f)) :
    (Fetch.program which k).Runs (45*(S+1)) file (fun out => out 3=f xs[k] ∧ WordBound S out ∧
      ∀ j,j∉Fetch.writes → out j=file j) := by
  have source : file (Fetch.source which)=encodeWords ((xs.take k).map f++f xs[k]::(xs.drop (k+1)).map f) := by
    rw [← mapped_split xs f k hk]; exact input
  have ki := array_index_bound xs f k S hk (by rw [← input]; exact size _)
  have h := Fetch.runs_program which ((xs.take k).map f) ((xs.drop (k+1)).map f) (f xs[k]) file S size source
    (by simpa only [map_take_length xs f k hk] using ki)
  rw [map_take_length xs f k hk] at h
  exact h

theorem node_runs (trees : List (Tree Nat)) (k : Nat) (hk : k<trees.length) (below : Tree Nat)
    (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file 2=encodeWords (trees.map outputCode)) (lower : file 4=outputCode below)
    (space : (outputCode (plug below (localAt trees k))).length≤S) :
    (Node.program k).Runs (100*(S+1)^2) file (fun out => out 4=outputCode (plug below (localAt trees k)) ∧
      WordBound S out ∧ Node.Saved file out) := by
  have source : file 2=encodeWords ((trees.take k).map outputCode++outputCode trees[k]::(trees.drop (k+1)).map outputCode) := by
    rw [← mapped_split trees outputCode k hk]; exact input
  have ki := array_index_bound trees outputCode k S hk (by rw [← input]; exact size _)
  have h := Node.runs_program ((trees.take k).map outputCode) ((trees.drop (k+1)).map outputCode) trees[k] below file S size source lower
    (by simpa only [map_take_length trees outputCode k hk] using ki)
    (by simpa only [localAt_eq trees k hk] using space)
  rw [map_take_length trees outputCode k hk] at h
  simpa only [localAt_eq trees k hk] using h

theorem member_length (words : List (List Bool)) (word : List Bool) (mem : word∈words) (L : Nat)
    (size : (encodeWords words).length≤L) : word.length≤L := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
  simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at size
  omega

end QuartetApprox.TreeWordInstall.Fixed
