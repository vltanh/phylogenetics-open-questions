# Licensing: public research and noncommercial reuse

**Status: proposal for maintainer approval. No new restriction is in force in this PR.**

Formal Phylogenetics aims to make its work publicly accessible, reusable for research and teaching, and attributable, while discouraging or preventing unauthorized commercial exploitation of material for which its contributors hold rights.

## The tradeoff

A license prohibiting commercial use is not open source under the [Open Source Definition](https://opensource.org/osd), which permits commercial use and sale. We must choose between strictly open-source terms and enforceable restrictions on commercial use of copyrightable material; calling the latter source-available or noncommercial public research is more accurate.

| Objective | Proposed terms for new material | Consequence |
| --- | --- | --- |
| Block unauthorized commercial use | [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) for original research manuscripts, documentation and eligible data; [PolyForm Noncommercial 1.0.0](https://polyformproject.org/licenses/noncommercial/1.0.0) for original Lean/software | Noncommercial use, adaptation and distribution subject to the respective terms; not OSI open source. CC BY-NC-SA includes attribution and share-alike. |
| Stay strictly open source | AGPL-3.0-only for eligible new software; CC BY-SA 4.0 for eligible new manuscripts/data, or continue Apache-2.0 where interoperability matters | Copyleft can limit proprietary redistribution (and AGPL has a network-source provision), but commercial use remains legal. |

The first option best matches an explicit noncommercial objective. PolyForm has permissions for qualifying educational institutions and other listed organizations; read the actual terms rather than promising that all industry-funded research is forbidden or permitted. A separate commercial permission could be available only from the relevant rightsholders, on terms they authorize.

## Existing material and third-party rights

The repository has already distributed work under Apache-2.0; its copyright license is irrevocable for recipients who comply with its terms. Do not purport to withdraw or retroactively restrict those grants. If a rightsholder releases a new version under different terms, prior Apache-licensed copies remain usable under Apache-2.0. Preserve original notices and separately licensed material. Do not relicense Mathlib, external contributions, papers, code, or data without the necessary rights or a compatible license.

Licenses govern rights in eligible expressions, not mathematical ideas, discoveries or methods themselves. Citation norms still matter even when copyright does not control the underlying idea. Human contribution and ownership also need to be assessed for AI-generated material.

Sources: [Apache-2.0, section 2](https://www.apache.org/licenses/LICENSE-2.0); [US Copyright Office](https://www.copyright.gov/help/faq/faq-general.html); [Creative Commons software guidance](https://creativecommons.org/faq/#can-i-apply-a-creative-commons-license-to-software).

## Palomar and interoperability

[Palomar's submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#25-repository-licence) requires one conventional root license file with an unambiguous standard SPDX identifier that matches `project.license` in the selected `formalization.yaml`. A mixed or custom root license may fail the registry's mechanical requirements. Prior registrations refer to immutable snapshots and their original license metadata; never rewrite that evidence.

Before choosing noncommercial terms for future work, confirm that the intended repository/license arrangement passes Palomar's license detection and that external contributions/dependencies permit it. If mixed manuscript/software terms cannot satisfy that contract, keep the registry and independently licensed submission repositories or authorized exports clearly separated; do not falsely label noncommercial code Apache-2.0 to pass preflight. Ensure any exported repository and source relationship meet Palomar's substantive-source rules.

## Adoption procedure

1. Confirm the desired commercial-use boundary with the maintainer: genuine open source with copyleft, or noncommercial source-available research.
2. Inventory existing license grants and ownership, and decide the exact scope of new terms and any separately licensed materials. Obtain consent from relevant contributors or rightsholders.
3. Confirm Palomar compatibility and select the repository/claim-export arrangement.
4. Adopt full unmodified standard license texts, explicit applicability and compatible notices; update citation metadata, contributor attestations and future Palomar metadata together.
5. Record the effective commit/date and preserve the old Apache-licensed history and provenance.

This PR moves a copy of the existing Apache-2.0 text to the repository root without changing the current grant. A separate license-adoption change is required before applying noncommercial terms. Obtain legal review before relying on restrictions or offering commercial exceptions.
