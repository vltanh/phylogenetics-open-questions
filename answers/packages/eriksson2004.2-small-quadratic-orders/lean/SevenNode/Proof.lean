module

public import SevenNode.Model

@[expose] public section

namespace SevenNode

/-- Equation (1) of Eriksson's model yields exactly the entries of the sorted column table. -/
theorem column_table (shape : Shape) :
    Function.Injective (column shape) ∧
      Set.range (column shape) = Set.range (rawColumn shape) := by
  -- Enumerate the 128 vertex labellings and count the six oriented edges.
  sorry

/-- Theorem 1, support certificates for the two explicit weight vectors. -/
theorem support_certificate (shape : Shape) : SupportCertificate shape := by
  -- Enumerate the pair minima and compatible supports.
  -- Reduce rational cone membership to independent sets of at most four columns.
  -- Implement and prove the integer determinant check for the two finite tables.
  sorry

/-- Theorem 2, reduced Gröbner bases in the original rings and their sizes. -/
theorem seven_node_basis (shape : Shape) :
    ReducedBasis shape ∧
      (RuleLeads shape 1).ncard = linearCount shape ∧
      (RuleLeads shape 2).ncard = quadraticCount shape := by
  have htable := column_table shape
  have hcertificate := support_certificate shape
  -- Orient the rules and reduce monomials in the graded weight/lex order.
  -- A distinct pair of standard monomials gives a disjoint cone collision after cancellation.
  -- Use coefficient cancellation within each grade for leading-term divisibility.
  -- Count the duplicate variables and the nonminimum quadratic pairs.
  sorry

/-- Complete compressed fiber used in Theorem 3. -/
theorem larger_fiber :
    largerFiber = {(C, A, A), (B, B, B)} := by
  -- Count the columns directly, or prove the root-closed face table.
  sorry

/-- Theorem 3. No set of degree-at-most-two polynomials generates this toric ideal. -/
theorem larger_no_quadratic_basis :
    ¬ ∃ G : Set LargerPoly, G ⊆ degreeAtMostTwo ∧ Ideal.span G = largerIdeal := by
  have hfiber := larger_fiber
  -- Collapse duplicate columns and project the cubic grade onto one of its two monomials.
  sorry

end SevenNode
