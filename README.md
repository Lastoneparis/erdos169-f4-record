# Erdős Problem #169, k = 4: new lower bounds f(4) > 4.4414845779 and f(4) > 4.4416705599

f(k) is the supremum of Σ_{n∈A} 1/n over sets A of positive integers that contain no k-term arithmetic progression ([erdosproblems.com/169](https://www.erdosproblems.com/169)).

This repository gives an explicit set A ⊂ ℕ with **no 4-term arithmetic progression** and

**Σ_{n∈A} 1/n ∈ [4.441484577938, 4.441484577992]**, hence **f(4) > 4.4414845779.**

**Update (25 Dec 2026, later the same day):** a second, independent construction, made of single-integer additions and removals on Walker's set, gives **f(4) > 4.4416705599**. See [single_edits/](single_edits/README.md).

**Update (26 Dec 2026), k = 3:** f(3) ≥ 3.02550335, up from 3.02527. It is built on toomasb's set, and most of the gain is a sharper evaluation and continuation of that construction. See [k3/](k3/README.md).

**Lean 4 proofs (26 Dec 2026):** both are machine-checked, with only the standard axioms. **f(3) > 3.0254574** ([lean_k3/](lean_k3/README.md)), built on toomasb's set. **f(4) > 4.441192619** ([lean_k4/](lean_k4/MODIFICATIONS.md)), using rolottr's Lean engine (Apache-2.0) with our data; it is above rolottr's Lean-verified 4.441121944348.

## Previous bounds for f(4)

| Bound | Source |
|---|---|
| 4.43975 | A. Walker, [arXiv:2203.06045](https://arxiv.org/abs/2203.06045) (base-55 Kempner set) |
| 4.441002 | S. Bendkule, 13-cone surgery (Dec 2026) |
| 4.441075 | [toomasb/erdos-169-records](https://github.com/toomasb/erdos-169-records) (Dec 2026) |
| 4.441121944348 | [rolottr/erdos-169-four-ap-reciprocals](https://github.com/rolottr/erdos-169-four-ap-reciprocals) (Lean 4, 21 Dec 2026) |
| **4.4414845779** | **this repository, cone set (25 Dec 2026)** |
| **4.4416705599** | **this repository, single-edit set, [single_edits/](single_edits/README.md) (25 Dec 2026)** |

## The set
The set is A = B + 1 with B = (K ∪ E(X)) \ E(U):
- K = K(S,55) is Walker's base-55 digit set, S = {0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47};
- E(z) is the cone of integers whose base-55 expansion is z followed by digits from S;
- [data/X.txt](data/X.txt) lists **848 tips**, whose cones are inserted. Each tip ends in a base-55 digit from {7, 29, 40, 51};
- [data/U.txt](data/U.txt) lists **292 prefixes** in K, whose cones are deleted.

The tips and deletions were chosen by an integer programme plus local search, not by greedy edits.

## Proof
[PROOF.md](PROOF.md) reduces 4-AP-freeness to four finite checks (A)–(D), with a complete proof of the lemma, and explains the rigorous enclosure of the sum.

## Verification
Two independently written checkers (numpy only):

```
python verify/check_cones.py       data/X.txt data/U.txt
python verify/independent_check.py data/X.txt data/U.txt
```

Each one:
1. checks (A)–(C);
2. scans every 4-AP through a tip in the box [0, 35 799 411], finding 0 among the 584 251 elements of B in the box;
3. bounds the sum rigorously.

`check_cones.py` also runs a theory-free brute force over B ∩ [0, 400 000]. A negative control (deleting almost no cones) makes it report 710 progressions. The output of a run is in [verify/output.txt](verify/output.txt). `independent_check.py` uses cruder elementary bounds for the sum, so its enclosure is wider, [4.44148211, 4.44148611], but still above the previous record.

## Search code
[search/e169_cone_surgery.py](search/e169_cone_surgery.py) holds the tip scan (carry-digit DFS), the covering model, the integer programme (scipy/HiGHS) and the local search that produced the set. It also has a third verifier, `verify`, which encloses the sum with mpmath interval arithmetic:

```
python search/e169_cone_surgery.py verify data/X.txt data/U.txt
```

It reports H(B+1) ∈ [4.441484577971162393914 ± 1e-21] (output in [verify/output_search_verify.txt](verify/output_search_verify.txt)).

## Integrity
SHA-256 sums of the data are in [SHA256SUMS](SHA256SUMS).

## Credits
The construction (cone surgery with tips ending in R = {7,29,40,51}, the integer programme and the lemma) was found with the AI system Claude Mythos (Anthropic), in a project run by Hugo Moriceau. Independent verification was done with Claude (Anthropic). The work builds on A. Walker's base-55 Kempner set and on the December 2026 cone and augmentation constructions cited above.

Not yet done: a Lean formalisation (contributions welcome) and peer review.

## License
MIT
