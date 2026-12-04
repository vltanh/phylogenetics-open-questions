import Mathlib

namespace BlobIsomorphism

/-- A branch-order comparison needs just the least label in each branch. -/
def leastPort (labels : Finset ℕ) (h : labels.Nonempty) : ℕ := labels.min' h

/-- Direction signs for traversing a compressed edge in the opposite order. -/
def reverseSigns (word : List ℤ) : List ℤ := word.reverse.map Neg.neg

/-- Permutation bound for a single compressed connected cubic core. -/
def branchingBound (vertices : ℕ) : ℕ := 6 * vertices * 2 ^ (vertices - 1)

end BlobIsomorphism
