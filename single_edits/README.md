# Second set: f(4) > 4.4416705599 by single-integer edits

## The set
E = (A \ Rem) ∪ F, where A = K(S,55) + 1 is Walker's base-55 set (with the same 21 digits S as in the main README).

[edits_G.txt](edits_G.txt):
- line 3: **F**, the 64,537 added integers (none in A, maximum 999,973,417);
- line 4: **Rem**, the 22,654 elements of A that are removed.

SHA-256 of `edits_G.txt`: `3c31c1511ccf91e2bf86409f9ed413172b3a9998f2f23fe3ff29ecdd6ac5de0b`.

**Σ_{n∈E} 1/n = H(A) − Σ_{Rem} 1/n + Σ_F 1/n ∈ [4.441670559916, 4.441670559969].** The search program's own arb enclosure is 4.441670559948478626973774 ± 3.7e-25.

## Proof of 4-AP-freeness
Let P be a 4-AP in E and split by how many terms of P lie in F.
- **No term in F:** then P ⊂ A, which has no 4-AP (Walker, Theorem 1.2: S is 4-free mod 55).
- **Exactly one term x ∈ F, at index i ∈ {0,1,2,3}:** the other three terms lie in A \ Rem ⊂ A. For each x and i, an exact base-55 carry automaton enumerates **all** d ≥ 1 for which the other three terms lie in A.
  - The automaton reads d from its least significant digit. Its state is (position capped at len(x−1), the three signed carries). A transition requires every resulting digit to lie in S. It accepts when all carries are 0 beyond the digits of x−1.
  - The set of such d is finite exactly when the co-accessible part of the automaton has no cycle, other than the leading-zero loop at the accepting state. This was checked for every x, and no x ∈ F has an infinite family.
  - The enumeration gives 27,016 progressions, and **every one contains an element of Rem**, so none of them lies in E.
- **Two or more terms in F:** two of them, x < y at indices i < j, fix d = (y − x)/(j − i), so every term is at most 4·max F. The program checks all pairs of F at all index pairs against a bitmap of E up to 4·max F, and finds **0** progressions.

## Checks run
- [check_one_F_term.py](check_one_F_term.py) and [check_two_F_terms.py](check_two_F_terms.py). Output: [output.txt](output.txt).
- [selftest_automaton.py](selftest_automaton.py) compares the automaton with brute force on 1,307 finite cases, including elements of F: 0 disagreements. Cases that the automaton flags as infinite, which never happen for elements of F, are exactly the ones where its list is incomplete.
- The search program's own verifier (C and Python, not included) independently found the same 27,016 progressions and 0 in the bounded case.

## Credits
This set was found by a Claude (Anthropic) agent working in this project. The method is a carry-automaton scan of candidate integers up to 10⁹, a conflict hypergraph, and simulated annealing over additions and removals. It overlaps with the deletions of rolottr/erdos-169-four-ap-reciprocals: 882 of their 1,231 deletions are in Rem. The checkers here were written separately from the search code.
