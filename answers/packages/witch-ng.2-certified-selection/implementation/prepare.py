"""Prepare matched WITCH-NG builds in new directories from the pinned source."""
from hashlib import sha256
from pathlib import Path
import argparse
import shutil

PINS = {
    'Cargo.toml': 'bc860d3271cbc5bab6248f194159e549ad32e1818bdc1070c914bd276eb0fd05',
    'Cargo.lock': '9f55e942f42a445d745a3052c39e59119c6f49a26dc66b3ac49ad13983d4f785',
    'src/main.rs': '6b7ac9ccca95dba15873b5fe140b53500802e0d9e2329fb6bbdcb3ed15164572',
    'src/score_calc.rs': 'cba6d33060f9e4c834144ceb261e5e280cfe4bcefc8259702a7d40537ae2cab2',
    'src/combined.rs': 'dffc4ecb1f7c2971074639e2a5b6b5f5e0890fc831b560681673da299b4a4c98',
    'src/external.rs': '89071fa40e1734877a3cda489806e53813db92dc83d128418ab7a89a94f31267',
}


def prepare(source, dest, baseline):
    for name, digest in PINS.items():
        if sha256((source / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Unexpected upstream file {name}')
    dest.mkdir(parents=True, exist_ok=False)
    for name in ('Cargo.lock', 'Cargo.toml', 'LICENSE', 'README.md'):
        shutil.copyfile(source / name, dest / name)
    shutil.copytree(source / 'src', dest / 'src')

    def patch(name, old, new, occurrences=1):
        path = dest / name
        original = path.read_text()
        if original.count(old) != occurrences:
            raise ValueError(f'Unexpected insertion point in {name}')
        path.write_text(original.replace(old, new))

    patch('Cargo.toml', '[dependencies.rmp]\nrmp =', '[dependencies.rmp]\nversion =')
    if baseline:
        return
    shutil.copyfile(Path(__file__).with_name('budget.rs'), dest / 'src/budget.rs')
    patch('src/main.rs', 'mod adder;', 'mod adder;\nmod budget;')
    patch('src/external.rs', '    config: &ExternalContext,',
          '    config: &ExternalContext,\n    database_size: Option<usize>,')
    patch('src/external.rs', '.arg("--max")',
          '.arg("--max")\n        .args(database_size.into_iter().flat_map(|n| [String::from("-Z"), n.to_string()]))')
    name = 'src/score_calc.rs'
    patch(name, 'chunk.iter(), &self.seq_ids, config)', 'chunk.iter(), &self.seq_ids, config, None)', 2)
    patch(name, 'let report_progress = config.show_progress;',
          'let budget = crate::budget::size(self, config)?;\n'
          '        let report_progress = config.show_progress && budget.is_none();')
    patch(name, 'config.show_progress.then', 'report_progress.then', 2)
    patch(name, 'let hmmsearch_results: Vec<(u32, u32, f64)> = self',
          'let hmmsearch_results: Vec<(u32, u32, f64)> = if let Some(b) = budget {\n'
          '            crate::budget::score(self, config, chunk_size, b)?\n'
          '        } else {\n            self')
    patch(name, '.collect();\n        let _ = tx.send(true);',
          '.collect()\n        };\n        let _ = tx.send(true);')
    patch(name, '        Ok(AdderPayload {',
          '        crate::budget::trace(&new_scores)?;\n        Ok(AdderPayload {')
    patch('src/combined.rs', 'all-against-all hmmsearch', 'profile search')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    prepare(args.source, args.dest, args.baseline)
