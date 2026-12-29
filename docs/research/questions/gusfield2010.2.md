# Enumerating legal minimal separators with missing character data

A compatible binary matrix with 2r + 2 characters and 5r + 2 taxa has exactly 2^r + 1 minimal separators for a particular same-character pair, all legal and smaller than the character count. If every column has at most h missing entries and at most k observed states, explicit enumeration takes O(2^(k+h) n m²) time for n taxa and m columns.

The unrestricted output size rules out the complete-data bound for explicit listing in Theorem 7. Every branch separator belongs to an inclusion-minimal parallel cover of the same-character pairs. This does not preclude compact formulations.

[Paper](../../../answers/packages/gusfield2010.2-missing-data-separators/docs/paper.pdf) · [Proof map](../../../answers/packages/gusfield2010.2-missing-data-separators/docs/FORMALIZATION.md)
