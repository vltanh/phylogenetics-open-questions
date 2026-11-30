#!/usr/bin/env python3
"""Generate exact statement targets and metadata; --check detects source drift.

This is a source packaging step, not a Lean elaborator or proof checker.
"""
from pathlib import Path
import argparse
import json
import re
import yaml

ROOT = Path(__file__).resolve().parents[1]
NS = 'SpeciesRemovalKernel'
TARGETS = [{'module': 'Gadgets', 'name': 'variable_forces', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'i D hd hm', 'source': 'Lemma 1: variable forcing for arbitrary deletions'}, {'module': 'Gadgets', 'name': 'clause_test', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'C K ha hb hc hd', 'source': 'Lemma 2: exact clause behavior with retained anchors'}, {'module': 'Main', 'name': 'gene_assignment_iff', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'F σ', 'source': 'Theorem 3: actual gene-tree assignment test'}, {'module': 'Main', 'name': 'feasible_iff', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'F D', 'source': 'Theorem 4: all feasible repairs are canonical assignments'}, {'module': 'Main', 'name': 'exact_bijection', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'F', 'source': 'Corollary 5: explicit assignment-repair equivalence'}, {'module': 'Main', 'name': 'exact_repair_count', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'F', 'source': 'Corollary 6: parsimonious counting identity'}, {'module': 'Main', 'name': 'ordinary_tree_reduction', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'F', 'source': 'Corollary 7: reduction on tidied ordinary binary trees'}, {'module': 'Compression', 'name': 'no_polynomial_compression', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'satTime removalTime hcompose hSAT', 'source': 'Theorem 8: compression barrier under explicit classical hypotheses'}, {'module': 'Taxa', 'name': 'taxon_count', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': '', 'source': 'Supporting identity: exactly 3n+6 species'}, {'module': 'Compression', 'name': 'reduction_parameter', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': 'x', 'source': 'Supporting identity: combined parameter 4n+6'}, {'module': 'Taxa', 'name': 'ordinary_species_valid', 'scope': '', 'context': 'variable {n : ℕ}\nopen SpeciesRemovalKernel.Tree\n', 'args': '', 'source': 'Supporting fact: unique species labels, full support and no unary nodes'}]


def signature(t):
    src = (ROOT / 'lean' / NS / (t['module'] + '.lean')).read_text()
    match = re.search(r'^theorem\s+' + re.escape(t['name']) + r'\b[\s\S]*?:= by', src, re.M)
    assert match, t['name']
    return match.group(0).removesuffix(':= by').rstrip()


def target_file(solution):
    imports = f'import {NS}.Compression\n' if solution else f'import {NS}.Defs\n'
    out = [imports, f'namespace {NS}Challenge\nopen {NS}\n']
    for i, t in enumerate(TARGETS):
        out.extend([f'\nsection Target{i}\n', t['context'], '\n', signature(t), ' := by\n  '])
        if solution:
            out.append(f'exact {NS}.{t["scope"]}{t["name"]} {t["args"]}\n')
        else:
            out.append('sorry\n')
        out.append(f'\nend Target{i}\n')
    out.append(f'\nend {NS}Challenge\n')
    return ''.join(out)


def metadata():
    result = {'version': 'v0.4', 'project': {'name': 'A kernelization barrier for species-removal gene-tree correction', 'description': 'Concrete parsimonious CNF-to-MinSpecRem reduction with deletion budget n and exactly 3n+6 species. No polynomial compression in budget plus species count under the classical SAT compression hypothesis.', 'authors': ['The-Anh Vu-Le'], 'license': 'Apache-2.0', 'responsible_maintainers': ['The-Anh Vu-Le']}, 'classification': {'arxiv': ['cs.DS', 'q-bio.PE'], 'msc2020': ['68Q27', '92D15', '05C05']}, 'sources': [{'title': 'A kernelization barrier for species-removal gene-tree correction', 'authors': ['The-Anh Vu-Le'], 'type': 'original-proof', 'location': 'docs/paper.pdf', 'relationship': 'other', 'note': 'Research draft. The eight numbered statements match source targets. Runtime accounting and external complexity theory are explicitly identified.'}, {'title': 'Gene tree correction for reconciliation and species tree inference: Complexity and algorithms', 'authors': ['Riccardo Dondi', 'Nadia El-Mabrouk', 'Krister M. Swenson'], 'id': 'doi:10.1016/j.jda.2013.06.001', 'type': 'article', 'location': 'Journal of Discrete Algorithms 25 (2014), 51–65', 'relationship': 'background', 'note': 'Original MinSpecRem model and open kernelization question dondi2014.3. Individual-leaf removal is not settled here.', 'author_endorsement': 'not-contacted'}, {'title': 'Infeasibility of instance compression and succinct PCPs for NP', 'authors': ['Lance Fortnow', 'Rahul Santhanam'], 'id': 'doi:10.1016/j.jcss.2010.06.007', 'type': 'article', 'location': 'Journal of Computer and System Sciences 77(1) (2011), 91–106', 'relationship': 'background', 'note': 'External CNF-SAT compression lower bound. The formal transfer theorem exposes this hypothesis and polynomial-time composition explicitly; neither is installed as an axiom.'}], 'related_formalizations': [], 'status': {'scope': 'The pinned Lean build and axiom audit passed for all 11 Solution targets. Explicit labelled binary-tree constructors, pruning and tidy invariance, MD cut predicate, variable/clause gadgets, solution bijection, parameter identities and compression pullback are supplied as Lean proofs. Classical SAT incompressibility and polynomial-time composition are explicit hypotheses; machine-level runtime and the external complexity lower bound are not formalized. Comparator and NanoDa remain unrun.', 'sorry_count': 0, 'sorry_in_definitions': 0}, 'automation': {'methods': [{'method': 'agent', 'models': ['GPT-6 Astra Pro'], 'framework': 'OpenAI Codex', 'tool_setup': 'Parallel research with independent mathematical and source review; literal-LCA exhaustive comparison with truth assignments; no Lean compilation.', 'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked', 'hardware': 'shared container'}, 'prompting_notes': 'Continue untouched theoretical GDL questions with high-impact results, one directory per question and PR, matching paper/Lean draft and Palomar package.'}], 'notes': 'Author-directed task; agents drafted and reviewed. No original-author endorsement or human line-by-line certification.'}, 'fidelity': {'divergences': 'No intended divergence for the eight numbered statements. The complexity transfer explicitly names external SAT and polynomial-time hypotheses. The source uses empty pruning markers and proves tidy invariance to the ordinary tree model.'}, 'review': {'status': 'agent-reviewed', 'reviewers': ['producing root Codex agent', 'independent conversion research agent', 'independent FastMulRFS research agent'], 'notes': 'Mathematical and source review, pinned Lean build, and standard axiom audit passed. Statement synchronization, source admissions, official metadata schema, finite checks, archive integrity and PDF layout checked separately.'}, 'acknowledgements': 'Lean 4, Mathlib, and the authors of the original correction model and SAT compression theorem.'}
    result["alignment"] = {"namespace": NS + "Challenge", "statements": [dict(source=t["source"], lean=NS+"Challenge."+t["name"], module=NS+".Solution", status="compiled-and-axiom-audited") for t in TARGETS]}
    return result


def outputs():
    folder = ROOT / 'lean' / 'palomar' / NS
    cfg = dict(challenge_module=NS + '.Challenge', solution_module=NS + '.Solution',
               theorem_names=[NS + 'Challenge.' + t['name'] for t in TARGETS], definition_names=[],
               permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = f'import {NS}.Compression\n\n' + '\n'.join(
        '#print axioms ' + NS + '.' + t['scope'] + t['name'] for t in TARGETS) + '\n'
    return {
        folder / 'Challenge.lean': target_file(False),
        folder / 'Solution.lean': target_file(True),
        folder / 'comparator.json': json.dumps(cfg, indent=2) + '\n',
        folder / 'formalization.yaml': yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True, width=100),
        ROOT / 'checks' / 'targets.json': json.dumps(TARGETS, indent=2, ensure_ascii=False) + '\n',
        ROOT / 'lean' / 'scripts' / 'Audit.lean': audit,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f'Source drift: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f'{len(TARGETS)} exact targets: ' + ('checked' if args.check else 'generated'))


if __name__ == '__main__':
    main()
