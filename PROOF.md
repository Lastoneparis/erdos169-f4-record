# Proof that the set is 4-AP-free, and how its sum is bounded

## Notation
- b = 55, S = {0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47} (Walker's 21 digits), R = {7,29,40,51}.
- K = K(S,55): the non-negative integers whose base-55 digits all lie in S.
- For an integer z ≥ 1, the cone below z is E(z) = { z·55^m + t : m ≥ 0, t ∈ K, t < 55^m }. These are the integers whose base-55 expansion is z followed by any number of digits from S.
- X is the set of tips (data/X.txt, 848 integers). U is the set of deleted prefixes (data/U.txt, 292 integers).
- B = (K ∪ E(X)) \ E(U). The claimed set is B + 1 ⊂ ℕ_{≥1}.

## Conditions (all checked by computer)
- **(A)** S has no 4-term AP modulo 55 with difference ≢ 0 (Walker's condition).
- **(B)** Every 4-term AP modulo 55 inside S ∪ R that meets R has an element of R at index 1 or 2 (indices 0..3). Difference 0 is allowed.
- **(C)** Every x ∈ X has x mod 55 ∈ R. Every u ∈ U lies in K \ {0}. U is prefix-free.
- **(D)** No 4-term AP lies in B ∩ [0, 3·max X] with an element of X at index 1 or 2.

## Lemma. (A)–(D) imply that B, hence B + 1, contains no 4-term AP.

**Structural facts.**
1. An element of B whose last base-55 digit lies in R is a tip itself. Elements of K, and elements z·55^m + t of E(z) with m ≥ 1, end in a digit of S. Here R ∩ S = ∅.
2. Let y ∈ B with last digit c ∈ S. Then y is not a tip, and y' = (y − c)/55 ∈ B. Indeed:
   - if y ∈ K, then y' ∈ K;
   - if y ∈ E(x) with m ≥ 1, then y' ∈ E(x);
   - if y' ∈ E(u) for some u ∈ U, then y = 55·y' + c ∈ E(u), a contradiction.

**Proof.** Suppose a 4-AP a < a+d < a+2d < a+3d lies in B, and choose one with the smallest last term.

- **Case 55 ∤ d.** The last digits form a 4-AP modulo 55 with nonzero difference, inside S ∪ R.
  - By (A), it meets R.
  - By (B), the term at index 1 or 2 has last digit in R. By fact 1, that term is a tip x.
  - Since x − d ≥ 0, we have d ≤ x, so every term is at most x + 2d ≤ 3x ≤ 3·max X. This contradicts (D).
- **Case 55 | d.** All four terms have the same last digit c.
  - If c ∈ R, all four terms are tips (fact 1). The one at index 1 is a tip and every term is at most max X, contradicting (D).
  - If c ∈ S, fact 2 maps the AP to the 4-AP (a−c)/55, …, with difference d/55 inside B. Its last term is smaller, contradicting the minimal choice. ∎

## Sum
- The cones E(x) for x ∈ X are pairwise disjoint and disjoint from K, because they contain a digit of R. The cones E(u) for u ∈ U lie in K and are pairwise disjoint, because U is prefix-free. Hence H(B+1) = H(K+1) + Σ_{x∈X} C(x) − Σ_{u∈U} C(u), where C(z) = Σ_{y∈E(z)} 1/(y+1).
- Two elementary bounds hold for every z ≥ 1:
  - 55/(34(z+1)) ≤ C(z) ≤ 1/(z+1) + 21/(34z);
  - C(z) = 1/(z+1) + Σ_{s∈S} C(55z+s).
  We expand the recursion until z ≥ 10^8, then apply the bounds.
- H(K+1) = 1 + Σ_{s∈S, s≥1} C(s), computed the same way. The result agrees with Walker's 4.43975336925….
