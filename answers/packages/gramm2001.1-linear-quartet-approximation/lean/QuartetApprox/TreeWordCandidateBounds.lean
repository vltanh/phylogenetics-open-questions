module
public import QuartetApprox.TreeWordLocalCollectionClock
public import QuartetApprox.TreeWordTuplePayload
public import QuartetApprox.TreeWordInstallerCall
@[expose] public section
namespace QuartetApprox.TreeWordCandidate
open TreeWordLocalCollection
open TreeWordRelabel (unary)

def memoryCoefficient (b : Nat) (t : Tree Nat) := 200+100*(b+(edgeNames t).length+1)
def memory (b : Nat) (t : Tree Nat) (L : Nat) := memoryCoefficient b t*(L+1)^2

theorem input_length (n : Nat) (data : Profile) : n≤(inputCode 3 n data).length := by
  have h := inputCode_length_tagStream 3 n data
  omega

theorem linear_square (L : Nat) : L+1≤(L+1)^2 := by nlinarith
theorem square_positive (L : Nat) : 1≤(L+1)^2 := Nat.one_le_pow 2 (L+1) (by omega)
theorem local_tree_bound (n L : Nat) (hn : n≤L) : 3*(n+2)^2≤12*(L+1)^2 := by nlinarith

theorem base_memory (b : Nat) (t : Tree Nat) (L : Nat) : 100*(L+1)^2≤ memory b t L := by
  exact Nat.mul_le_mul_right _ (by unfold memoryCoefficient; omega)
theorem memory_classes (b : Nat) (t : Tree Nat) (n L : Nat) (hn : n≤L) : 5*n≤ memory b t L := by
  have h := base_memory b t L
  have hs := linear_square L
  omega
theorem memory_three (b : Nat) (t : Tree Nat) (L : Nat) : 3≤ memory b t L := by
  have h := base_memory b t L
  have hs := square_positive L
  omega
theorem memory_edges (b : Nat) (t : Tree Nat) (L : Nat) : (edgeNames t).length≤ memory b t L := by
  have hcoef : (edgeNames t).length≤ memoryCoefficient b t := by unfold memoryCoefficient; omega
  have hs := Nat.mul_le_mul_left (memoryCoefficient b t) (square_positive L)
  simp only [Nat.mul_one] at hs
  unfold memory
  simpa only [Nat.mul_one] using hcoef.trans hs
theorem memory_tree (b : Nat) (t : Tree Nat) (n L : Nat) (hn : n≤L) : 3*(n+2)^2≤ memory b t L :=
  (local_tree_bound n L hn).trans ((by gcongr; decide : 12*(L+1)^2≤100*(L+1)^2).trans (base_memory b t L))
theorem memory_collection (b : Nat) (t : Tree Nat) (n L : Nat) (hn : n≤L) :
    (edgeNames t).length*(2*(3*(n+2)^2)+1)≤ memory b t L := by
  have ht := local_tree_bound n L hn
  have hs := square_positive L
  have hinside : 2*(3*(n+2)^2)+1≤25*(L+1)^2 := by omega
  calc
    _ ≤ (edgeNames t).length*(25*(L+1)^2) := Nat.mul_le_mul_left _ hinside
    _ = (25*(edgeNames t).length)*(L+1)^2 := by ring
    _ ≤ memoryCoefficient b t*(L+1)^2 := Nat.mul_le_mul_right _ (by unfold memoryCoefficient; omega)
theorem memory_anchors (b : Nat) (t : Tree Nat) (n L : Nat) (hn : n≤L) : b*(2*n+1)≤ memory b t L := by
  have hs := linear_square L
  have hin : 2*n+1≤3*(L+1)^2 := by omega
  calc
    _ ≤ b*(3*(L+1)^2) := Nat.mul_le_mul_left _ hin
    _ = (3*b)*(L+1)^2 := by ring
    _ ≤ memoryCoefficient b t*(L+1)^2 := Nat.mul_le_mul_right _ (by unfold memoryCoefficient; omega)

/-- Both actual serialized payloads fit the same polynomial memory bound;
the returned local trees retain their true optionCode natural labels. -/
theorem installer_wire_memory {b : Nat} (t : Tree Nat) (valid : onLabels b t)
    (anchors : Fin b → Nat) (injective : Function.Injective anchors) (n L : Nat) (hn : n≤L)
    (anchorBound : ∀ i,anchors i<n) (extra : Finset Nat) (sub : extra⊆Finset.range n)
    (loc : Nat → Finset Nat) (N : Fin (edgeNames t).length → Tree Nat)
    (localLabels : ∀ i,(labels (N i)).Perm (TreeWordLocalInput.vertices extra loc (actualEdge anchors t i))) :
    (TreeWordInstall.wire t anchors (localFamily anchors t N)).length≤ memory b t L := by
  let anchorWord := encodeWords ((List.ofFn anchors).map unary)
  let localWord := encodeWords ((edgeNames t).map
    (fun e => outputCode (localFamily anchors t N (e.image (TreeWordTemplate.anchorLabel anchors)))))
  have hA : anchorWord.length≤3*b*(L+1)^2 := by
    have hh := TreeWordLocalInput.encodeWords_length_bound ((List.ofFn anchors).map unary) n (by
      intro word hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simpa only [unary,List.length_replicate] using Nat.le_of_lt (anchorBound i))
    have hlin := linear_square L
    have ha : 2*n+1≤3*(L+1)^2 := by omega
    have hp := Nat.mul_le_mul_left b ha
    simp only [List.length_map,List.length_ofFn] at hh
    exact (hh.trans hp).trans_eq (by ring)
  have hN : ∀ i,(outputCode (N i)).length≤3*(n+2)^2 := by
    intro i
    exact TreeWordLocalBackend.output_size n extra sub loc _ (N i) (localLabels i)
  have hW : localWord.length≤25*(edgeNames t).length*(L+1)^2 := by
    have hh := storedWords_length (List.finRange (edgeNames t).length).reverse N (3*(n+2)^2) (fun i _ => hN i)
    rw [storedWords_family anchors injective t valid N] at hh
    have ht := local_tree_bound n L hn
    have hs := square_positive L
    have hi : 2*(3*(n+2)^2)+1≤25*(L+1)^2 := by omega
    have hm := Nat.mul_le_mul_left (edgeNames t).length hi
    simp only [List.length_reverse,List.length_finRange] at hh
    exact hh.trans (by nlinarith)
  have hlen : (TreeWordInstall.wire t anchors (localFamily anchors t N)).length=
      2*anchorWord.length+2*localWord.length+2 := by
    rw [TreeWordInstall.wire_eq]
    simp only [encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,List.length_nil,anchorWord,localWord]
    ring
  rw [hlen]
  have hs := square_positive L
  unfold memory memoryCoefficient
  nlinarith

end QuartetApprox.TreeWordCandidate
