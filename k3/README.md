# k = 3: f(3) ≥ 3.0255033

This folder gives a new lower bound for Erdős problem #169 with k = 3, that is, for sets with no 3-term arithmetic progression:

**f(3) ≥ 3.02550335** (exact rational lower bound; the doubling tail is dropped)

The previous record is 3.02527301 (toomasb, Dec 2026). The gain is +2.30 × 10⁻⁴.

## Credit: this is built on toomasb's construction
The set starts from toomasb's 18-block set T ([toomasb/erdos-169-records](https://github.com/toomasb/erdos-169-records), `claude/e169/Ffull.txt`, commit 9d39339). The gain splits roughly as follows. The last row was recomputed exactly (+4.59 × 10⁻⁵); the first two come from the search run's evaluator:

| part of the gain | source |
|---|---|
| +1.18 × 10⁻⁴ | a sharper (Jensen) estimate of the infinite tail of **toomasb's own set**, in place of the n/N bound. The same set is already worth 3.02539 |
| +0.66 × 10⁻⁴ | continuing toomasb's block family (26 more blocks) past 7.6 × 10⁹ instead of doubling |
| +0.46 × 10⁻⁴ | new: 3,633 integers added to T and 9 removed (`data/edits_final.json`) |

## The set
- **F2** = (T \ R) ∪ S has 4,047,112 integers, max 7,640,445,263. It is given as `data/F2.txt.gz` and can be rebuilt from toomasb's file with `verify/rebuild_F2.py`. SHA-256 of F2.txt: `ab09a954…7099289`.
- **Extension:** above max F2, 26 blocks are added (`data/ext_plan.json`; digits lowest first). In each pattern:
  - `w` is a digit from a 40-element set mod 275, strictly 3-AP-free;
  - `c` is a digit from {0,1} mod 3;
  - the top digit is not padded.

  A block E is placed at X = 2N − 1 + max(0, W − N), where N is the current maximum.

## Proof that the set has no 3-term progression
1. **F2 has no 3-AP.** `verify/ap3.c` (written independently of the search code) checks every pair: 2,703,819,384,330 pairs, 0 progressions (`verify/output.txt`).
2. **Each extension block has no 3-AP** (digit lemma). Every digit set is *strictly* 3-AP-free modulo its base, which is checked exhaustively in `verify/sumcheck.py`, and the top digit set is 3-AP-free in the integers.
3. **Gluing lemma.** Let A ⊂ [1,N] and E ⊂ [1,W] be 3-AP-free, with X ≥ 2N − 1 and W ≤ X − N + 1. Then A ∪ (X + E) is 3-AP-free. Applying this by induction to F2 and the 26 blocks gives a 3-AP-free infinite set.

## The sum
`verify/sumcheck.py` computes three things:
- Σ ⌊10⁴⁵/x⌋ over F2, an exact lower bound;
- for each block, a Jensen bound over at most 20,000 pieces (Σ 1/(X+e) ≥ c²/Σ(X+e) on each piece), also in floored integers;
- nothing for anything beyond the blocks, which only lowers the bound.

Output:
```
finite part  >= 3.02478970072372943147788070308
ext blocks   >= 0.0007136543452374281464
TOTAL f(3)   >= 3.02550335506896685962
```

A second, independent evaluation (`verify/final_eval.py`, using interval arithmetic and also keeping the doubling tail) gives ≥ 3.025503383434815470.

## Second checker and search code
`verify/brute3.c`, `verify/vadd.py` and `verify/final_eval.py` (with `blocks.py`) are the checkers of the search run; they are separate from `ap3.c` and `sumcheck.py`.
