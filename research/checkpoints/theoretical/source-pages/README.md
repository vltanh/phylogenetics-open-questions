# Original formulation page index

The [page index](source-locations.tsv) covers the 4,527 theoretical IDs in the [pinned source table](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv). Every ID maps to a primary PDF with a SHA-256 digest and the original paper citation. Page numbers count physical PDF pages starting at one. The catalogue's printed page or section appears alongside.

| Match in the primary PDF | Rows |
|---|---:|
| Entire normalized quotation on one page | 3,636 |
| Entire normalized quotation on several pages | 15 |
| Distinctive fragment on one page | 702 |
| Full passage still requires a page check | 174 |

The matching operation uses the quotation previously transcribed in the companion paper library. It compares both reading-order and layout-preserving text extraction. Normalization joins hyphenated line breaks, folds case and Unicode compatibility characters, and removes punctuation. The fragment check looks for 32, 24, 16 or 12 contiguous words and accepts a window size only if all its matching windows point to the same page. The token count is a lower bound on the matching span. Mathematical symbols and equation layout require visual inspection before assessing hypotheses. A located source passage is evidence about where to read the question. Its literature status and mathematical review are recorded in the [outcome ledger](../theoretical-outcomes.tsv).

Three IDs have wording corrections between the original question index and the pinned TSV. For `pplacer.1`, `evans2004.2` and `lin2018.1` we matched the paper, item number and source location explicitly. The mapping basis is recorded per row.

To reproduce, supply the pinned TSV and the companion paper library's `papers/` directory. Use Python 3.14 or later and Poppler's `pdftotext`. The output directory holds the table and a local SQLite index of the extracted pages. Keep the database in disk-backed scratch.

```sh
mkdir -p "$HOME/.local/state/agent-scratch/phylo-source-pages"
python inventory.py questions.tsv /path/to/lean4-phylo-library/papers "$HOME/.local/state/agent-scratch/phylo-source-pages"
```
