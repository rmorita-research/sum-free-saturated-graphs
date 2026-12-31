module

public import A399668

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions `A399668.SumFree` and `A399668.Saturated` come from `A399668.Lower`, with the
same statements as in `Challenge.lean`. The proofs are in `A399668.Lower` (lower bounds) and
`A399668.Upper` (construction).
-/

namespace A399668

theorem edges_lower_nlogn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (hsf : SumFree G f) (hsat : Saturated G f)
    (hpos : ∀ v, 0 < f v) :
    Fintype.card V * (Nat.log 2 (Fintype.card V) / 2 - 1) ≤ 4 * G.edgeFinset.card :=
  nlogn_bound hsf hsat hpos

theorem two_mul_sub_five_lt_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (hsf : SumFree G f) (hsat : Saturated G f)
    (hpos : ∀ v, 0 < f v) (hn : 43 ≤ Fintype.card V) :
    2 * Fintype.card V - 5 < G.edgeFinset.card :=
  gt_two_n_sub_five hsf hsat hpos hn

theorem exists_edges_le_nlogn (n : ℕ) (hn : 4 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (_ : DecidableRel G.Adj) (g : W → ℕ),
      Fintype.card W = n ∧ SumFree G g ∧ Saturated G g ∧ (∀ w, 0 < g w) ∧
      G.edgeFinset.card ≤ (Nat.log 2 n + 2) * n :=
  upper_bound n hn

end A399668
