//! Compare isolated matchers on banded and fully supplied matrices.
#[path = "../matching.rs"]
mod matching;
#[path = "../sparse.rs"]
mod sparse;
use ahash::AHashMap;
use std::time::Instant;

fn run(n: usize, full: bool) {
    let mut weights = AHashMap::new();
    for i in 0..n {
        if full {
            for j in 0..n {
                weights.insert((i as u32, j as u32), 1.0);
            }
        } else {
            for offset in [0, 1, 4, 16, 64] {
                if i + offset < n {
                    weights.insert((i as u32, (i + offset) as u32), 1.0);
                }
            }
        }
    }
    let identity: Vec<_> = (0..n as i32).collect();
    for t in 0..=6 {
        for position in 0..2 {
            let dense = (t + position) % 2 == 0;
            let input = weights.clone();
            let start = Instant::now();
            let mapping = if dense {
                matching::solve_matching_problem((n, n), input)
            } else {
                sparse::solve_matching_problem((n, n), input)
            };
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(mapping, identity);
            if t > 0 {
                let kind = if full { "full" } else { "band" };
                let mode = if dense { "dense" } else { "sparse" };
                println!("{kind},{n},{},{t},{position},{mode},{elapsed}", weights.len());
            }
        }
    }
}

fn main() {
    println!("shape,side,keys,trial,position,method,ns");
    for n in [256, 512, 1024, 2048, 4096] {
        run(n, false);
    }
    for n in [128, 256, 512] {
        run(n, true);
    }
}
