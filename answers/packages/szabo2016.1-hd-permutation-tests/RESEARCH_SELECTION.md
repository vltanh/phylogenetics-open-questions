# Source question and scope

Szabo's dissertation is identified by
<https://doi.org/10.15476/elte.2016.008>. The DOI host did not serve the full text
to this session. The source passages were read in the complete dissertation
transcription at
<https://doczz.net/doc/8033020/approaches-to-efficient-multiple-sequence-alignment-and-p...>:
original pages 101-102 (section 5.4), 104-106 (subtree filtering and section 5.6).
The transcription identifies the author, title, institution, year, and original
pagination; we do not represent it as an authoritative-host PDF download.

The original pipeline uses a minimum subtree size and a minimum percentage of
leaves containing HD. Its proposed neutral simulation changes uniformly chosen
sites according to a substitution matrix. Independent mutation alone does not
imply unconditional exchangeability for an arbitrary fixed ancestral word;
the known-ancestor stratification in this draft is material.

We also cloned and searched the author's three public repositories at these
revisions. Their checked code/configuration contains sequence filters,
clustering, subtree extraction, realignment, and visualization, but we found no
implemented conditional HD tail test or randomization test.

| Repository | Inspected revision |
| --- | --- |
| [APP-HD-pattern-runner](https://github.com/ador/APP-HD-pattern-runner) | `37166c1d86e8bfa9aeb8ae5e729d28e0600b4a77` |
| [PhyTreeSearch](https://github.com/ador/PhyTreeSearch) | `577e0a60db101ccee16705a28ca9177078fa4982` |
| [ProteinPatternSearch](https://github.com/ador/ProteinPatternSearch) | `9cf77d83575108141bafd3046ef9f1ccf7762e81` |

The finite rank bounds require invariant laws. The graph encoding concerns the maximum score threshold. Model adequacy, the complexity of the source problem and the cost of the implementation are outside the formal results.
