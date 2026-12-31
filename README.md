# Sum-free edge-saturated graphs (OEIS A399668): a Lean formalization

This Lean 4 / Mathlib project formalizes the exact formula for
[OEIS A399668](https://oeis.org/A399668), the minimum number `a(n)` of edges of a sum-free
edge-saturated labelled graph on `n` vertices.

**The formula is not ours.** It is due to Jeff Sponaugle, who obtained it with the
AI model Fable 5.2 and [posted it to the SeqFan mailing list](https://groups.google.com/g/seqfan/c/kDUc9-jkNvw)
on 17 November 2026 with a PDF and an exhaustive check up to `n = 71`, adding that "more rigor is
needed". A complete written proof is in the
[README of Sponaugle's repository](https://github.com/jeffsponaugle/Mathpub/blob/7d01b49b878583aa3efa7a20c87d79ec3ddbf3f5/A39966E/README.md)
(directory `A39966E`, commit `7d01b49`, 12 December 2026). This project follows that proof and
checks it by machine.

## The problem

Label the vertices of a finite simple graph with positive integers (labels may repeat).

* The labelling is **sum-free** if no vertex label equals the sum of the labels of two or
  more distinct neighbours of that vertex.
* The labelled graph is **edge-saturated** if adding any missing edge destroys
  sum-freeness.

`a(n)` is the minimum number of edges of such a graph on `n` vertices. The problem and the terms
`a(1..9) = 0, 1, 2, 3, 5, 7, 9, 11, 13` are due to Gordon Hamilton.

## Results (statements in [`Challenge.lean`](Challenge.lean))

`minEdges n` is `a(n)`, and `level r` is the least `c` with `r + 1 ≤ 2^(c+1) + c`.

| Lean name | Statement |
| --- | --- |
| `A399668.edgeCounts_nonempty` | admissible graphs exist for every `n`, so `a(n)` is a true minimum |
| `A399668.minEdges_eq_sum` | `a(n) = level 1 + level 2 + … + level n` |
| `A399668.closed_form` | if `2^c + c ≤ n + 1 ≤ 2^(c+1) + c`, then `a(n) = c n - 2^(c+1) - c(c-3)/2 + 2` |
| `A399668.minEdges_eq_iff` | for `n ≥ 4`: `a(n) = 2n - 5` exactly when `n ≤ 9` |
| `A399668.minEdges_bounds` | `n log₂ n - 5n ≤ a(n) ≤ n log₂ n` for `n ≥ 1` |
| `A399668.tendsto_minEdges` | `a(n) / (n log₂ n) → 1` |

The formula, the closed form and the range of `2n - 5` are Sponaugle's results. Sponaugle's README also states
`a(n) = n log₂ n - Θ(n)`, which is stronger than the last line; the explicit constants in
`minEdges_bounds` were worked out here from the closed form.
The next terms are `a(10) = 16`, `a(11) = 19`, `a(12) = 22`.

## Proof outline

1. **Basic lemmas** ([`Lower.lean`](A399668/Lower.lean)). Equal labels are adjacent. If `u, v` are
   not adjacent and `f(u) > f(v)`, then `f(u) - f(v)` is a sum of labels of neighbours of `u`
   with smaller labels.
2. **Lower bound** ([`ExactLower.lean`](A399668/ExactLower.lean)). Order the vertices by label,
   with ties broken arbitrarily, and count each edge at its later endpoint. Counting subset sums
   shows that at most `2^(c+1) + c - 1` vertices have `c` or fewer earlier neighbours. Summing over
   `c` gives `a(n) ≥ level 1 + … + level n`.
3. **Construction** ([`ExactUpper.lean`](A399668/ExactUpper.lean)). One infinite list of labels,
   `1 | 2, 1, 3 | 4, 1, 3, 5, 7 | 8, 1, 3, …, 15 | …`, works for every `n`: its first `n` entries
   carry a sum-free edge-saturated graph in which the `r`-th vertex has at most `level r`
   earlier neighbours.
4. **Value of `a(n)`** ([`Exact.lean`](A399668/Exact.lean)). The two bounds agree; the closed form
   and the other statements follow by induction and estimates.

The formula, the infinite graph in step 3 and the strategy of the lower bound follow Sponaugle's README.
There are two differences. The count of repeated labels in step 2 uses a shorter argument. In step 3
the power of two comes first in its level (Sponaugle lists it after the smaller odd labels), so the
first `n` vertices can form a different graph, and the edge count is adapted to this order.

## Scope and limitations

* Neither Sponaugle nor Hamilton has been contacted about this formalization.
* We found no earlier Lean proof of the formula (search on 2026-12-31: OEIS, SeqFan, Palomar,
  Hexagon, GitHub and the web). That search cannot rule one out.

## Authorship and AI use

The Lean proofs and this text were produced by an AI agent (Claude Opus 5.5 and Claude Opus 5.6, in
Claude Code) at the request of Ryosuke Morita, who chose to formalize Sponaugle's result and has not
read the Lean code. A separate AI review
(Claude Fable 5.2) checked the note, the statements and the sources; no human has reviewed the Lean code.
Correctness of the proofs rests on the Lean kernel and Comparator; see
`formalization.yaml` for the structured disclosure.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The Lean toolchain is `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`.
Submission to Palomar goes through <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
