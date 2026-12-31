module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-!
# The minimum number of edges of a sum-free edge-saturated graph (OEIS A399668)

A *labelled graph* here is a finite simple graph `G` on a vertex type `V` together with a
labelling `f : V → ℕ` by positive integers. Labels may repeat.

* `f` is **sum-free** on `G` if no vertex label equals the sum of the labels of two or more
  distinct neighbours of that vertex.
* `(G, f)` is **edge-saturated** if adding any missing edge `uv` (with `u ≠ v`) makes the
  labelling no longer sum-free.

OEIS A399668 (Gordon Hamilton) asks for `a(n)`, the minimum number of edges of a sum-free
edge-saturated labelled graph on `n` vertices. It is called `minEdges n` below.

The formula for `a(n)`, its closed form, the growth rate `n log₂ n - Θ(n)` and the fact that
`a(n) = 2n - 5` holds only for `4 ≤ n ≤ 9` are due to Jeff Sponaugle, who obtained them with the AI
model Fable 5.2. They were announced on the SeqFan mailing list on 17 November 2026
(<https://groups.google.com/g/seqfan/c/kDUc9-jkNvw>), with the remark that "more rigor is needed";
a complete written proof is in <https://github.com/jeffsponaugle/Mathpub>, directory `A39966E`.
This project formalizes that result; it claims no new mathematical result.

* `edgeCounts_nonempty`: admissible graphs exist for every `n`, so `a(n)` is a true minimum;
* `minEdges_eq_sum`: `a(n) = ∑ r = 1..n, level r`, where `level r` is the least `c` with
  `r + 1 ≤ 2 ^ (c + 1) + c`;
* `closed_form`: if `2 ^ c + c ≤ n + 1 ≤ 2 ^ (c + 1) + c`, then
  `a(n) = c n - 2 ^ (c + 1) - c (c - 3) / 2 + 2`, stated without subtraction or division;
* `minEdges_eq_iff`: for `n ≥ 4`, `a(n) = 2n - 5` if and only if `n ≤ 9`;
* `minEdges_bounds`: `n log₂ n - 5 n ≤ a(n) ≤ n log₂ n` for `n ≥ 1`;
* `tendsto_minEdges`: `a(n) / (n log₂ n) → 1`.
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

/-- The numbers of edges of sum-free edge-saturated graphs with positive labels on `n`
vertices. -/
@[expose] def edgeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (f : Fin n → ℕ),
    (∀ v, 0 < f v) ∧ SumFree G f ∧ Saturated G f ∧ G.edgeSet.ncard = m}

/-- `a(n)`, the least element of `edgeCounts n`. -/
@[expose] noncomputable def minEdges (n : ℕ) : ℕ := sInf (edgeCounts n)

/-- `level r` is the least `c` with `r + 1 ≤ 2 ^ (c + 1) + c`. -/
@[expose] noncomputable def level (r : ℕ) : ℕ := sInf {c | r + 1 ≤ 2 ^ (c + 1) + c}

/-- There is a sum-free edge-saturated graph with positive labels on `n` vertices, for every `n`. -/
theorem edgeCounts_nonempty (n : ℕ) : (edgeCounts n).Nonempty := by
  sorry

/-- **Exact value** (Sponaugle). -/
theorem minEdges_eq_sum (n : ℕ) :
    minEdges n = ∑ r ∈ Finset.Icc 1 n, level r := by
  sorry

/-- **Closed form** (Sponaugle): `a(n) = c n - 2 ^ (c + 1) - c (c - 3) / 2 + 2`. For every `n` there is
exactly one such `c`. -/
theorem closed_form (n c : ℕ) (h₁ : 2 ^ c + c ≤ n + 1) (h₂ : n + 1 ≤ 2 ^ (c + 1) + c) :
    2 * minEdges n + 2 ^ (c + 2) + c ^ 2 = 2 * c * n + 3 * c + 4 := by
  sorry

/-- The pattern `2n - 5` of the first terms stops at `n = 9` (Sponaugle). -/
theorem minEdges_eq_iff {n : ℕ} (hn : 4 ≤ n) : minEdges n = 2 * n - 5 ↔ n ≤ 9 := by
  sorry

/-- `a(n)` is within `5 n` of `n log₂ n`. -/
theorem minEdges_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n - 5 * n ≤ minEdges n ∧ (minEdges n : ℝ) ≤ n * Real.logb 2 n := by
  sorry

/-- `a(n)` is asymptotic to `n log₂ n`. -/
theorem tendsto_minEdges : Filter.Tendsto
    (fun n : ℕ => (minEdges n : ℝ) / (n * Real.logb 2 n)) Filter.atTop (nhds 1) := by
  sorry

end A399668
