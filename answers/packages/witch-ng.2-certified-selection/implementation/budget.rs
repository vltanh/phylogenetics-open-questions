//! Shortlist profile identifiers by the best word overlap in each row interval.
use crate::{config::ExternalContext, external::hmmsearch, score_calc::ScoringCtxt};
use anyhow::{ensure, Result};
use rayon::prelude::*;
use seq_io::fasta::{OwnedRecord, Reader};
use std::{cmp::Reverse, collections::HashMap, env, fs::OpenOptions};

type Hits = Vec<(u32, u32, f64)>;

fn words(sequence: &[u8]) -> Vec<u64> {
    let mut keys = Vec::new();
    let mut run = 0_usize;
    let mut key = 0_u64;
    for &symbol in sequence {
        if symbol == b'-' {
            continue;
        }
        if !symbol.is_ascii_alphabetic() {
            run = 0;
            key = 0;
            continue;
        }
        key = (key << 8) | u64::from(symbol.to_ascii_uppercase());
        run += 1;
        if run >= 8 {
            keys.push(key);
        }
    }
    keys.sort_unstable();
    keys.dedup();
    keys
}

struct Rows {
    postings: HashMap<u64, Vec<usize>>,
    count: usize,
}

impl Rows {
    fn load(ctx: &ScoringCtxt) -> Result<Self> {
        let mut postings: HashMap<u64, Vec<usize>> = HashMap::new();
        let mut count = 0;
        let mut reader = Reader::from_path(ctx.base_dir.join("subsets/0.afa"))?;
        for record in reader.records() {
            for key in words(&record?.seq) {
                postings.entry(key).or_default().push(count);
            }
            count += 1;
        }
        ensure!(ctx.hmm_ctxt.metadata[0].sequence_range == (0, count), "invalid root range");
        for model in &ctx.hmm_ctxt.metadata {
            let (lo, hi) = model.sequence_range;
            ensure!(lo < hi && hi <= count, "invalid model range");
        }
        Ok(Self { postings, count })
    }

    fn choose(&self, query: &OwnedRecord, ctx: &ScoringCtxt, budget: usize, minimum: usize) -> Vec<usize> {
        let mut votes = vec![0_usize; self.count];
        for key in words(&query.seq) {
            if let Some(rows) = self.postings.get(&key) {
                for &row in rows {
                    votes[row] += 1;
                }
            }
        }
        if votes.iter().copied().max().unwrap_or(0) < minimum {
            return (0..ctx.hmm_ctxt.num_hmms()).collect();
        }
        let mut ranks: Vec<_> = ctx.hmm_ctxt.metadata.iter().enumerate().map(|(i, model)| {
            let (lo, hi) = model.sequence_range;
            (Reverse(*votes[lo..hi].iter().max().unwrap()), i)
        }).collect();
        ranks.select_nth_unstable(budget - 1);
        ranks.truncate(budget);
        ranks.into_iter().map(|(_, i)| i).collect()
    }
}

pub fn size(ctx: &ScoringCtxt, config: &ExternalContext) -> Result<Option<usize>> {
    let Some(value) = env::var_os("WITCH_BUDGET") else { return Ok(None) };
    let b = value.to_string_lossy().parse::<usize>()?;
    ensure!(b > 0, "WITCH_BUDGET must be a positive integer");
    if b >= ctx.hmm_ctxt.num_hmms() {
        return Ok(None);
    }
    ensure!(config.db.is_none(), "budgeted search requires checkpointing off");
    ensure!(!ctx.queries.is_empty() && ctx.seq_ids.len() == ctx.queries.len(),
            "expected nonempty queries with unique names");
    Ok(Some(b))
}

pub fn score(ctx: &ScoringCtxt, config: &ExternalContext, batch: usize, b: usize) -> Result<Hits> {
    let minimum = env::var_os("WITCH_MIN_OVERLAP")
        .map(|v| v.to_string_lossy().parse::<usize>()).transpose()?.unwrap_or(0);
    let rows = Rows::load(ctx)?;
    let h = ctx.hmm_ctxt.num_hmms();
    let mut batches = Vec::new();
    let mut fallbacks = 0_usize;
    for chunk in ctx.queries.chunks(batch) {
        let mut groups = vec![Vec::new(); h];
        let choices: Vec<_> = chunk.par_iter().map(|q| rows.choose(q, ctx, b, minimum)).collect();
        for (q, models) in chunk.iter().zip(choices) {
            fallbacks += usize::from(models.len() == h);
            for model in models {
                groups[model].push(q);
            }
        }
        for (i, records) in groups.into_iter().enumerate() {
            if !records.is_empty() {
                batches.push((i as u32, chunk.len(), records));
            }
        }
    }
    let pairs = batches.iter().map(|(_, _, v)| v.len()).sum::<usize>();
    ensure!(pairs == (ctx.queries.len() - fallbacks) * b + fallbacks * h, "incomplete routing");
    if let Some(path) = env::var_os("WITCH_ROUTE_LOG") {
        let mut routes = vec![Vec::new(); ctx.queries.len()];
        for (model, _, records) in &batches {
            for q in records {
                routes[ctx.seq_ids[std::str::from_utf8(&q.head)?] as usize].push(*model);
            }
        }
        let out = OpenOptions::new().create_new(true).write(true).open(path)?;
        serde_json::to_writer(out, &routes)?;
    }
    tracing::info!("budgeted search models={} queries={} comparisons={} batches={} fallbacks={}",
                   h, ctx.queries.len(), pairs, batches.len(), fallbacks);
    let parts: Result<Vec<Hits>> = batches.into_par_iter().map(|(i, n, records)| {
        let hits = hmmsearch(&ctx.hmm_path(i), records.into_iter(), &ctx.seq_ids, config, Some(n))?;
        Ok(hits.into_iter().map(|(q, score)| (i, q, score)).collect())
    }).collect();
    Ok(parts?.into_iter().flatten().collect())
}

pub fn trace(scores: &[Vec<(u32, f64)>]) -> Result<()> {
    if let Some(path) = env::var_os("WITCH_SELECTION_LOG") {
        let out = OpenOptions::new().create_new(true).write(true).open(path)?;
        serde_json::to_writer(out, scores)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::words;
    #[test]
    fn distinct_ungapped_words() {
        assert_eq!(words(b"acgt-ACGT"), vec![u64::from_be_bytes(*b"ACGTACGT")]);
        assert_eq!(words(b"AAAAAAAAAAAA").len(), 1);
        assert!(words(b"ACTG?ACTG").is_empty());
        assert!(words(b"AC").is_empty());
    }
}
