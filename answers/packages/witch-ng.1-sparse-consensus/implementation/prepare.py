"""Prepare the pinned WITCH-NG release with matched dense and sparse code paths."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil

PINS = {
    "Cargo.toml": "bc860d3271cbc5bab6248f194159e549ad32e1818bdc1070c914bd276eb0fd05",
    "Cargo.lock": "9f55e942f42a445d745a3052c39e59119c6f49a26dc66b3ac49ad13983d4f785",
    "src/main.rs": "6b7ac9ccca95dba15873b5fe140b53500802e0d9e2329fb6bbdcb3ed15164572",
    "src/adder.rs": "040f0abb6075d85bfc2d517cf767e7fb46e6b5a857596334922377881d1ba573",
    "src/matching.rs": "a64c0b9a77182be60765d8c404c73c1b0cfd0ad0956d803e1a4f972504be8477",
}


def prepare(source, destination):
    for name, digest in PINS.items():
        if sha256((source / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected source file {name}")
    destination.mkdir(parents=True, exist_ok=False)
    for name in ("Cargo.toml", "Cargo.lock", "LICENSE", "README.md"):
        shutil.copyfile(source / name, destination / name)
    shutil.copytree(source / "src", destination / "src")
    shutil.copyfile(Path(__file__).with_name("matching.rs"), destination / "src/sparse.rs")

    def edit(name, a, b):
        p = destination / name
        s = p.read_text()
        if s.count(a) != 1:
            raise ValueError(f"Unexpected source at {name}")
        p.write_text(s.replace(a, b))

    edit("Cargo.toml", "[dependencies.rmp]\nrmp =", "[dependencies.rmp]\nversion =")
    edit("src/main.rs", "mod matching;", "mod matching;\nmod sparse;")
    edit("src/sparse.rs", "let expected = dense(shape.0, &map);",
         "let expected = dense(shape.0, &map);\n"
         "        assert_eq!(expected, crate::matching::solve_matching_problem(shape, map.clone()));")
    file = "src/adder.rs"
    edit(file, "    let dp_solutions:", """    let mode = std::env::var("WITCH_MATCHER").unwrap_or_else(|_| "sparse".to_owned());
    anyhow::ensure!(matches!(mode.as_str(), "dense" | "sparse" | "check"), "unknown matcher");
    let start = std::time::Instant::now();
    let dp_solutions:""")
    edit(file, "                solve_matching_problem((n, m), w)", """                match mode.as_str() {
                    "dense" => solve_matching_problem((n, m), w),
                    "sparse" => crate::sparse::solve_matching_problem((n, m), w),
                    _ => {
                        let dense = solve_matching_problem((n, m), w.clone());
                        let sparse = crate::sparse::solve_matching_problem((n, m), w);
                        assert_eq!(dense, sparse, "query index {}", i);
                        sparse
                    }
                }""")
    edit(file, "    let mut compact_homologies =",
         '    eprintln!("matching_ns={}", start.elapsed().as_nanos());\n'
         '    let mut compact_homologies =')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    prepare(args.source, args.destination)
