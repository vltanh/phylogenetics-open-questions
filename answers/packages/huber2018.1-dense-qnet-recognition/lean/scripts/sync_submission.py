#!/usr/bin/env python3
"""Make independent Palomar source copies; --check performs no writes.

Both artifacts import only Mathlib. Solution includes every source proof;
Challenge copies identical definitions and statement headers, replacing proof
bodies with deliberate holes. No theorem or axiom from the solution is imported
into the challenge. This is text synchronization, not Lean compilation.
"""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ('Defs', 'Main', 'Orders', 'Assembly', 'Randomized')
DECL = re.compile(r'^(?:(?:private|noncomputable) )*(?:def|abbrev|structure|inductive|lemma|theorem)\b', re.M)
PROOF = re.compile(r'^(?:private )?(?:lemma|theorem)\b')
TARGETS = (
    'pairCluster_eq_minimal', 'every_nonsingleton_is_pair', 'hierarchy_recovered',
    'endpoint_step_exact', 'endpoint_fold_bounds', 'local_order_recovery',
    'qnet_type_count', 'median_decode_split', 'median_decode_cycle',
    'split_projection_reads_flag', 'cycle_projection_reads_flag',
    'hierarchy_assembly', 'reconstructed_local_orders', 'reconstruct_admissible',
    'reconstruction_serialization', 'recognition_complete', 'recognition_sound',
    'one_cell_trinet_obstruction', 'trace_indistinguishable',
    'every_coordinate_required', 'randomized_distinct_query_lower_bound',
)


def body(path: Path) -> str:
    text = path.read_text()
    text = re.sub(r'^import .*\n', '', text, flags=re.M)
    text = re.sub(r'^set_option .*\n', '', text, flags=re.M)
    text = re.sub(r'^namespace DenseQnet\s*\n', '', text, flags=re.M)
    text = re.sub(r'^end DenseQnet\s*$', '', text, flags=re.M)
    text = re.sub(r'^variable .*\n', '', text, flags=re.M)
    return text.strip()


def trim_tail_comment(text: str) -> str:
    # Documentation before the next declaration is not part of this proof.
    return re.sub(r'\n\s*/\*.*?\*/\s*$', '', text, flags=re.S)


def challenge_holes(text: str) -> str:
    starts = list(DECL.finditer(text))
    result = [text[:starts[0].start()]]
    for j, start in enumerate(starts):
        stop = starts[j + 1].start() if j + 1 < len(starts) else len(text)
        chunk = text[start.start():stop]
        if PROOF.match(chunk):
            delimiter = re.search(r':=\s*(?:by\b|Iff\.rfl\b|rfl\b)', chunk)
            if not delimiter:
                raise ValueError(f'Unrecognized proof declaration: {chunk[:100]}')
            chunk = chunk[:delimiter.start()] + ':= by\n  sorry\n\n'
        result.append(chunk)
    return ''.join(result)


def artifacts() -> dict[Path, str]:
    header = 'import Mathlib\n\nset_option autoImplicit false\nopen scoped BigOperators\n\nnamespace DenseQnetChallenge\n\nvariable {α : Type*} [DecidableEq α]\n\n'
    joined = '\n\n'.join(body(ROOT / 'DenseQnet' / f'{m}.lean') for m in MODULES)
    footer = '\n\nend DenseQnetChallenge\n'
    solution = header + joined + footer
    challenge = header + challenge_holes(joined) + footer
    audit = """import Lean.Elab.Command
import DenseQnet.Assembly
import DenseQnet.Randomized
import DenseQnet.Solution

"""
    audit += ''.join(f'#print axioms DenseQnet.{name}\n' for name in TARGETS)
    audit += """
open Lean Elab Command

elab "#auditDenseQnet" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`DenseQnet).isPrefixOf moduleName && moduleName != `DenseQnet.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms declaration
        unless axioms.all (allowed.contains ·) do
          throwError m!"Unexpected axioms in {declaration}: {axioms}"
  logInfo m!"Audited {count} declarations; only the permitted standard axioms occur."

#auditDenseQnet
"""
    return {
        ROOT / 'palomar/DenseQnet/Solution.lean': solution,
        ROOT / 'palomar/DenseQnet/Challenge.lean': challenge,
        ROOT / 'scripts/Audit.lean': audit,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, text in artifacts().items():
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f'Stale artifact: {path.relative_to(ROOT)}')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    print('Independent Challenge/Solution and audit source are synchronized.')


if __name__ == '__main__':
    main()
