#!/usr/bin/env python3
"""Regenerate literal finite-graph proof data. No Lean execution is performed."""
from pathlib import Path
from core_oracle import get_data, BASE

def array_of_lists(name, rows):
    body=',\n'.join('  ['+', '.join(map(str,r))+']' for r in rows)
    return f'def {name} : Array (List ℕ) := #[\n{body}\n]\n\n'
def array_of_nats(name, values):
    body=',\n'.join('  '+', '.join(map(str,values[i:i+100])) for i in range(0,len(values),100))
    return f'def {name} : Array ℕ := #[\n{body}\n]\n\n'

data=get_data()
modules=[]
for n,d in data.items():
    name=f'Core{n}'
    modules.append(name)
    lines=['import NNINeighborhoods.CoreDefs\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace NNINeighborhoods\n\n',
           '/- Generated literal graph data. All closed proofs are uncompiled drafts. -/\n',
           array_of_lists(f'trees{n}',d['trees']),array_of_lists(f'neighbors{n}',d['neighbors']),
           f'theorem universe{n}_insertion : trees{n}.toList = insertionTrees {n} := by decide\n\n',
           f'theorem universe{n}_count : trees{n}.size = {len(d["trees"])} := by decide\n\n',
           f'theorem universe{n}_nodup : trees{n}.toList.Nodup := by decide\n\n']
    for c in d['cases']:
        i=c['shape_id']
        lines.append(array_of_nats(f'labels{i}',c['labels']))
        lines.append(f'def coreData{i} : FiniteGraphData :=\n  ⟨neighbors{n}, {c["source"]}, labels{i}⟩\n\n')
        lines.append(f'theorem core{i}_rows_exact : RowsExact {n} trees{n} coreData{i} := by decide\n\n')
        lines.append(f'theorem core{i}_certificate : RowConditions coreData{i} := by decide\n\n')
        lines.append(f'theorem core{i}_full_change : fullChangeSix trees{n} coreData{i} =\n    {c["full_change"]} := by decide\n\n')
        lines.append(f'theorem core{i}_shape_multiplicity : shapeMultiplicity {n} {i} trees{n} =\n    {c["multiplicity"]} := by decide\n\n')
        lines.append(f'theorem core{i}_source_shape :\n    coreShape {n} (trees{n}.getD coreData{i}.source []) = {i} := by decide\n\n')
        if n<=6:
            lines.append(f'theorem core{i}_diameter_bound :\n    ∀ v : Fin coreData{i}.rows.size, graphLevel coreData{i} v ≤ {c["diameter_from_source"]} := by decide\n\n')
    lines.append('end NNINeighborhoods\n')
    all_text = ''.join(lines)
    import re
    proof_blocks = re.findall(r'theorem[\s\S]*? := by decide\n\n', all_text)
    data_text = all_text
    for block in proof_blocks:
        data_text = data_text.replace(block, '')
    (BASE/'lean'/'NNINeighborhoods'/f'{name}Data.lean').write_text(data_text)
    proofs = f'import NNINeighborhoods.{name}Data\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace NNINeighborhoods\n\n' + ''.join(proof_blocks) + 'end NNINeighborhoods\n'
    (BASE/'lean'/'NNINeighborhoods'/f'{name}.lean').write_text(proofs)
print('Generated',len(modules),'modules;',sum(len(d['trees']) for d in data.values()),'vertices.')
