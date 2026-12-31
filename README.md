# Sum-free edge-saturated graphs (OEIS A399668)

This Lean 4 / Mathlib project proves that the minimum number of edges of a sum-free
edge-saturated labelled graph on `n` vertices, the sequence
[OEIS A399668](https://oeis.org/A399668), grows like `n log n`. It also shows that the
pattern `a(n) = 2n - 5` suggested by the first nine terms fails for every `n ≥ 43`.

## The problem

Label the vertices of a finite simple graph with positive integers (labels may repeat).

* The labelling is **sum-free** if no vertex label equals the sum of the labels of two or
  more distinct neighbours of that vertex.
* The labelled graph is **edge-saturated** if adding any missing edge destroys
  sum-freeness.

`a(n)` is the minimum number of edges of such a graph on `n` vertices. The OEIS lists
`a(1..9) = 0, 1, 2, 3, 5, 7, 9, 11, 13`.

## Results (statements in [`Challenge.lean`](Challenge.lean))

| Lean name | Statement |
| --- | --- |
| `A399668.edges_lower_nlogn` | every such graph on `n` vertices has `n * (⌊log₂ n⌋ / 2 - 1) ≤ 4 * #edges` |
| `A399668.two_mul_sub_five_lt_edges` | every such graph on `n ≥ 43` vertices has more than `2n - 5` edges |
| `A399668.exists_edges_le_nlogn` | for every `n ≥ 4` there is such a graph on `n` vertices with at most `(⌊log₂ n⌋ + 2) * n` edges |

Together: `a(n) = Θ(n log n)`, and `a(n) > 2n - 5` for `n ≥ 43`.

## Proof outline

1. **Equal labels are adjacent.** If two non-adjacent vertices had the same label, adding
   the edge between them could not create a forbidden sum, contradicting saturation. So
   each label class is a clique.
2. **Differences are subset sums.** If `u, v` are non-adjacent and `f(u) > f(v)`, adding
   `uv` must create a forbidden sum at `u`, so `f(u) - f(v)` is a nonempty sum of labels
   of neighbours of `u` with smaller labels.
3. **Counting.** If `u` has `d` neighbours with smaller labels, the vertices with smaller
   labels not adjacent to `u` take at most `2^d - 1` distinct label values. So a vertex
   whose label has rank `j` among the distinct labels satisfies `j + 1 ≤ d + 2^d`. With
   the clique bound, the degree of `u` is at least `(size of its label class - 1) + d`.
4. **Lower bounds.** Summing these degree bounds gives `edges_lower_nlogn`. A weighting
   argument (weight `6 - (class size + d)` per vertex, with a table of the minimal `d` for
   ranks `j < 20`) gives `5n ≤ 2|E| + 52`, hence `two_mul_sub_five_lt_edges`.
5. **Construction.** Vertices `1, 2, 4, …, 2^k` and the odd numbers `3, 5, …, 2m + 1`
   with `m < 2^k`, labelled by themselves. The powers of two form a clique, and each odd
   number `x` is joined to the powers `2^i` with `2 ≤ 2^i < x`. Binary expansions give
   both sum-freeness and saturation, and the powers of two cover every edge.

Files: [`A399668/Lower.lean`](A399668/Lower.lean) (steps 1 to 4) and
[`A399668/Upper.lean`](A399668/Upper.lean) (step 5); [`Solution.lean`](Solution.lean)
connects them to the Challenge statements.

## Scope and limitations

* The sequence `a(n)` is not defined in Lean. The theorems bound every admissible graph
  from below and exhibit an admissible graph from above, which is equivalent.
* The values `a(1..9)` were rechecked by computer (nauty + Z3), outside Lean.
* Novelty: a literature search (OEIS, GitHub, arXiv and the web, with alternative
  terminology) found no earlier work on this problem, but novelty is not established.

## Authorship and AI use

The mathematics, the Lean proofs and this text were produced by an AI agent
(Claude Opus 5.5, in Claude Code) at the request of the author, Ryosuke Morita. The author
chose the topic and the overall approach, followed the proof through an informal
explainer, and did not read the Lean code. Correctness of the formal statements' proofs
rests on the Lean kernel and Comparator; see `formalization.yaml` for the structured
disclosure.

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
