# Modifications to rolottr's project (Apache-2.0, section 4(b))

This folder is a copy of [rolottr/erdos-169-four-ap-reciprocals](https://github.com/rolottr/erdos-169-four-ap-reciprocals) (Copyright 2026 Nicolas Fernando Martini; see LICENSE and NOTICE). rolottr's engine and proofs are unchanged.

## What changed
- **Data.** `greedyA.txt` (1,032 additions) and `greedyB.txt` (1,274 removals) now hold a subset of our single-edit set (`../single_edits/edits_G.txt`). The subset keeps:
  - the additions with offset below 55⁴/3;
  - the removals that lie in K(4).

  The selection is made by `select_edits.py`, which we added.
- **Target constant.** It is now 4441192619146/10¹² in `make.py`, `project/Record/Main.lean`, `project/Challenge.lean` and `project/Solution.lean`.

## Result
```lean
theorem Record.precise : ENNReal.ofReal ((4441192619146 : ℝ)/1000000000000) < Erdos169.f 4
```
- **Axioms:** `[propext, Classical.choice, Quot.sound]`, with no `sorry` and no `native_decide`.
- **rolottr's independent Python checker** (`python3 check.py greedyA.txt greedyB.txt`) gives `CHECK PASS`, with the modified sum in [4.441192619147113386543, 4.441192619147113386543] (identical to about 30 decimals). This bound is above rolottr's 4.441121944348.

Made with Claude (Anthropic) in a project directed by Hugo Moriceau.
