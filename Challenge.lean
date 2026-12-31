module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-!
# Sum-free edge-saturated graphs (OEIS A399668)

A *labelled graph* here is a finite simple graph `G` on a vertex type `V` together with a
labelling `f : V → ℕ` by positive integers. Labels may repeat.

* `f` is **sum-free** on `G` if no vertex label equals the sum of the labels of two or more
  distinct neighbours of that vertex.
* `(G, f)` is **edge-saturated** if adding any missing edge `uv` (with `u ≠ v`) makes the
  labelling no longer sum-free.

OEIS A399668 (Gordon Hamilton) asks for `a(n)`, the minimum number of edges of a sum-free
edge-saturated labelled graph on `n` vertices. The listed terms `a(1..9) = 0,1,2,3,5,7,9,11,13`
suggest `a(n) = 2n - 5` for `n ≥ 4`. The three theorems below show that this pattern does not
continue, and that `a(n)` grows like `n log n`:

* `edges_lower_nlogn`: every such graph on `n` vertices has
  `n * (⌊log₂ n⌋ / 2 - 1) ≤ 4 * #edges`;
* `two_mul_sub_five_lt_edges`: every such graph on `n ≥ 43` vertices has more than `2n - 5` edges;
* `exists_edges_le_nlogn`: for every `n ≥ 4` there is such a graph on `n` vertices with at most
  `(⌊log₂ n⌋ + 2) * n` edges.

Hence `a(n) = Θ(n log n)` and `a(n) > 2n - 5` for all `n ≥ 43`.
Here `/` and `-` are natural-number division and truncated subtraction, and `Nat.log 2 n` is
`⌊log₂ n⌋`.
-/

namespace A399668

/-- `f` is sum-free on `G`: for every vertex `x` and every set `S` of at least two (distinct)
neighbours of `x`, the sum of the labels on `S` differs from the label of `x`. -/
@[expose] def SumFree {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ (x : V) (S : Finset V), (∀ w ∈ S, G.Adj x w) → 2 ≤ S.card → ∑ w ∈ S, f w ≠ f x

/-- `(G, f)` is edge-saturated: for any two distinct non-adjacent vertices `u, v`, the labelling
`f` is not sum-free on the graph `G` with the edge `uv` added. -/
@[expose] def Saturated {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ SumFree (G ⊔ SimpleGraph.edge u v) f

/-- Lower bound of order `n log n`: a sum-free edge-saturated graph with positive labels on
`n` vertices has `n * (⌊log₂ n⌋ / 2 - 1) ≤ 4 * #edges`. -/
theorem edges_lower_nlogn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (hsf : SumFree G f) (hsat : Saturated G f)
    (hpos : ∀ v, 0 < f v) :
    Fintype.card V * (Nat.log 2 (Fintype.card V) / 2 - 1) ≤ 4 * G.edgeFinset.card := by
  sorry

/-- The apparent formula `2n - 5` fails from `n = 43` on: a sum-free edge-saturated graph with
positive labels on `n ≥ 43` vertices has more than `2n - 5` edges. -/
theorem two_mul_sub_five_lt_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (hsf : SumFree G f) (hsat : Saturated G f)
    (hpos : ∀ v, 0 < f v) (hn : 43 ≤ Fintype.card V) :
    2 * Fintype.card V - 5 < G.edgeFinset.card := by
  sorry

/-- Upper bound of order `n log n`: for every `n ≥ 4` there is a sum-free edge-saturated graph
with positive labels on exactly `n` vertices with at most `(⌊log₂ n⌋ + 2) * n` edges. -/
theorem exists_edges_le_nlogn (n : ℕ) (hn : 4 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (_ : DecidableRel G.Adj) (g : W → ℕ),
      Fintype.card W = n ∧ SumFree G g ∧ Saturated G g ∧ (∀ w, 0 < g w) ∧
      G.edgeFinset.card ≤ (Nat.log 2 n + 2) * n := by
  sorry

end A399668
