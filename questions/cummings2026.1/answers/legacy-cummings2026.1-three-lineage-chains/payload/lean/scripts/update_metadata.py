#!/usr/bin/env python3
"""Regenerate the proof map and official v0.4 metadata from the selected targets."""
from pathlib import Path
import json,csv
import yaml
L=Path(__file__).resolve().parents[1];P=L.parent
T=json.loads((L/'scripts/targets.json').read_text())
metadata={
'version':'v0.4',
'project':{'name':'Two-coordinate compression of serial hybridizations and a sharp quintet boundary',
 'description':'Partial answer to cummings2026.1: exact rooted-history kernel compression for arbitrary serial 2-cycles with at most three entering lineages; positive mimicry, stochastic inverse and open ambiguity at every finite cycle count, with a sharp actual quintet obstruction at four lineages.',
 'authors':['The-Anh Vu-Le'],'license':'Apache-2.0','responsible_maintainers':['The-Anh Vu-Le']},
'classification':{'arxiv':['q-bio.PE','math.PR'],'msc2020':['92D15','60J70','05C90']},
'sources':[
 {'title':'Two-coordinate compression of serial hybridizations and a sharp quintet boundary','authors':['The-Anh Vu-Le'],'type':'original-proof','location':'docs/paper.pdf','relationship':'other','note':'Accompanying draft; numbered finite statements and proof route match the Lean draft.'},
 {'title':'Identifiability of phylogenetic networks and quintet concordance factors','authors':['Joseph Cummings','Maize Curiel','Bryan Currie','Bryson Kagy','Udani Ranasinghe','John A. Rhodes'],'id':'arxiv:2608.03544','type':'paper','location':'https://arxiv.org/abs/2608.03544','relationship':'background','note':'Section 2.2 specifies independent inheritance; Section 5 leaves the analysis of arbitrary 2-cycle chains open.','author_endorsement':'not-contacted'},
 {'title':'Identifiability of Level-1 Species Networks from Gene Tree Quartets','authors':['Elizabeth S. Allman','Hector Baños','Marina Garrote-Lopez','John A. Rhodes'],'id':'doi:10.1007/s11538-024-01339-4','type':'paper','location':'https://doi.org/10.1007/s11538-024-01339-4','relationship':'background','note':'Lemma 4 gives the prior quartet-CF 2-cycle suppression result, explicitly credited.','author_endorsement':'not-contacted'}],
'related_formalizations':[],
'status':{'scope':'Complete source-reviewed, uncompiled proof drafts for the exact finite routing kernels, arbitrary products and continuation interface, stochastic half-inheritance inverse, open collision region, and finite genealogical quintet weights and gap. Standard continuous-time NMSC construction, general graph semantics, Python refinement and operation-cost interpretation are explained separately on paper. Only the independent Challenge has intentional admissions.','sorry_count':0,'sorry_in_definitions':0},
'automation':{'methods':[{'method':'agent','models':['GPT-6 Astra Pro'],'framework':'OpenAI Codex','tool_setup':'Parallel research agent and coordinating-agent independent mathematical/source review; two independently written exact labelled-genealogy oracles.','prompting_notes':'Choose untouched quartet/quintet species-network questions, strengthen the result, and provide paper, source-reviewed Lean draft without compilation, and Palomar package.'}],
 'notes':'No human endorsement, compiled Lean result, executed axiom audit, Comparator/NanoDa acceptance, or external submission is claimed.'},
'fidelity':{'divergences':'All selected finite statements are copied literally into independent Challenge/Solution interfaces. The paper derives the primitive NMSC edge/routing laws and finite-state aggregation; the formal code proves the displayed finite identities and an arbitrary continuation theorem. A continuous-time stochastic-process or general network-graph formalization is not claimed.'},
'review':{'status':'self-assessed','reviewers':['OpenAI Codex research agent','OpenAI Codex coordinating agent'],'notes':'Mathematical/source audit and independent exact calculations; proof source remains uncompiled.'},
'alignment':{'namespace':'TwoCycleChainsChallenge','statements':[{'source':source,'lean':'TwoCycleChainsChallenge.'+name,'module':'TwoCycleChains.Solution','status':'source-reviewed-uncompiled','note':'Complete source proof supplied; uncompiled, without kernel replay.'} for module,name,source in T]},
'acknowledgements':'Lean 4 and Mathlib; the original authors and their prior coalescent, quartet and quintet results credited in the manuscript.'}
(L/'formalization.yaml').write_text('# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json\n'+yaml.safe_dump(metadata,sort_keys=False,allow_unicode=True,width=100))
lines=['# Paper-to-proof map','','Status: source-reviewed Lean draft, uncompiled. All definitions and target signatures are synchronized.','','| Paper statement | Lean declaration | Module |','| --- | --- | --- |']
for module,name,source in T:lines.append(f'| {source} | `TwoCycleChains.{name}` | `{module}.lean` |')
lines += ['','## Semantic boundaries','','The source primitive probabilities are exactly the finite Kingman edge formulas and independent parental routing sums derived in the paper. The `RTree` completion enumerator derives the actual unrooted quintet observation weights through finite rooted mergers. The arbitrary continuation theorem is the formal interface for embedding a chain in a surrounding network. Continuous-time probability measures, general species-network graph semantics, Python program refinement and RAM cost are not claimed as Lean theorems.','', 'The open-set results concern the explicit strict polynomial parameter regions. The equality criterion is for complete rooted-history kernels; a particular observed network may identify less.']
(P/'PROOF_MAP.md').write_text('\n'.join(lines)+'\n')
qfile=P.parent/'questions.tsv'
if qfile.exists():
 for row in csv.DictReader(qfile.open(),delimiter='\t'):
  if row['id']=='cummings2026.1':
   row['draft_status']='Partial';row['lean_verification']='source-reviewed, uncompiled'
   (P/'QUESTION.json').write_text(json.dumps(row,ensure_ascii=False,indent=2)+'\n');break
print(json.dumps({'alignment_statements':len(T),'metadata':'lean/formalization.yaml'}))
