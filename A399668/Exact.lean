module

public import Mathlib
public import A399668.ExactLower
public import A399668.ExactUpper

public section

/-!
# OEIS A399668: the exact value of `a(n)`

`minEdges n` is `a(n)`. Its value, its closed form and the comparison with `2 n - 5` are results
of J. Sponaugle, obtained with Fable 5.2 (posted to the SeqFan mailing list on 17 November 2026;
complete written proof in the directory `A39966E` of `jeffsponaugle/Mathpub` on GitHub).
-/

namespace A399668
open Finset

/-- The numbers of edges of sum-free edge-saturated graphs with positive labels on `n`
vertices. -/
@[expose] def edgeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (f : Fin n → ℕ),
    (∀ v, 0 < f v) ∧ SumFree G f ∧ Saturated G f ∧ G.edgeSet.ncard = m}

/-- `a(n)`. -/
@[expose] noncomputable def minEdges (n : ℕ) : ℕ := sInf (edgeCounts n)

theorem isLeast_edgeCounts (n : ℕ) : IsLeast (edgeCounts n) (∑ r ∈ Icc 1 n, level r) := by
  classical
  have hlow : ∀ m ∈ edgeCounts n, ∑ r ∈ Icc 1 n, level r ≤ m := by
    rintro m ⟨G, f, hpos, hsf, hsat, rfl⟩
    have h := exact_lower hsf hsat hpos
    rwa [Fintype.card_fin, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h
  have hmem : (optGraph n).edgeSet.ncard ∈ edgeCounts n :=
    ⟨optGraph n, optLab n, fun v => lab_pos v, sumFree_opt n, saturated_opt n, rfl⟩
  have hle : (optGraph n).edgeSet.ncard ≤ ∑ r ∈ Icc 1 n, level r := by
    have h := edges_opt_le n
    rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h
  refine ⟨?_, hlow⟩
  rw [le_antisymm (hlow _ hmem) hle]; exact hmem

theorem edgeCounts_nonempty (n : ℕ) : (edgeCounts n).Nonempty :=
  ⟨_, (isLeast_edgeCounts n).1⟩

theorem minEdges_eq_sum (n : ℕ) : minEdges n = ∑ r ∈ Icc 1 n, level r :=
  (isLeast_edgeCounts n).csInf_eq

lemma minEdges_succ (n : ℕ) : minEdges (n + 1) = minEdges n + level (n + 1) := by
  rw [minEdges_eq_sum, minEdges_eq_sum, sum_Icc_succ_top (by omega)]

lemma minEdges_zero : minEdges 0 = 0 := by simp [minEdges_eq_sum]

lemma level_eq {r c : ℕ} (h1 : 2 ^ c + c ≤ r + 1) (h2 : r + 1 ≤ 2 ^ (c + 1) + c) :
    level r = c := by
  apply le_antisymm (level_le_iff.2 h2)
  by_contra h
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have := level_le_iff.1 (show level r ≤ d by omega)
  omega

lemma closed_form_aux (n : ℕ) : ∀ c, 2 ^ c + c ≤ n + 1 → n + 1 ≤ 2 ^ (c + 1) + c →
    2 * minEdges n + 2 ^ (c + 2) + c ^ 2 = 2 * c * n + 3 * c + 4 := by
  induction n with
  | zero =>
    intro c h1 h2
    have := Nat.one_le_two_pow (n := c)
    obtain rfl : c = 0 := by omega
    simp [minEdges_zero]
  | succ n ih =>
    intro c h1 h2
    rw [minEdges_succ, level_eq h1 h2]
    by_cases h : 2 ^ c + c ≤ n + 1
    · have := ih c h (by omega)
      nlinarith
    · rcases c with _ | d
      · simp at h
      · have h3 := ih d (by rw [pow_succ] at h1 h; have := Nat.one_le_two_pow (n := d); omega)
          (by omega)
        have h4 : n + 1 = 2 ^ (d + 1) + d := by omega
        have e1 : 2 ^ (d + 1 + 2) = 4 * 2 ^ (d + 1) := by ring
        have e2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
        rw [e1]; rw [e2] at h3
        nlinarith

theorem closed_form (n c : ℕ) (h₁ : 2 ^ c + c ≤ n + 1) (h₂ : n + 1 ≤ 2 ^ (c + 1) + c) :
    2 * minEdges n + 2 ^ (c + 2) + c ^ 2 = 2 * c * n + 3 * c + 4 :=
  closed_form_aux n c h₁ h₂

lemma exists_level (n : ℕ) : ∃ c, 2 ^ c + c ≤ n + 1 ∧ n + 1 ≤ 2 ^ (c + 1) + c := by
  refine ⟨level n, ?_, level_le_iff.1 le_rfl⟩
  rcases h : level n with _ | d
  · simp
  · have := mt level_le_iff.2 (show ¬ level n ≤ d by omega)
    omega

theorem minEdges_ten : minEdges 10 = 16 := by
  have := closed_form 10 3 (by norm_num) (by norm_num)
  norm_num at this; omega

lemma lt_minEdges {n : ℕ} (hn : 10 ≤ n) : 2 * n - 5 < minEdges n := by
  induction n, hn using Nat.le_induction with
  | base => rw [minEdges_ten]; norm_num
  | succ n hn ih =>
    have h : 1 < level (n + 1) := by
      by_contra h
      have := level_le_iff.1 (show level (n + 1) ≤ 1 by omega)
      norm_num at this; omega
    rw [minEdges_succ]; omega

theorem minEdges_eq_iff {n : ℕ} (hn : 4 ≤ n) : minEdges n = 2 * n - 5 ↔ n ≤ 9 := by
  constructor
  · intro h
    by_contra h'
    have := lt_minEdges (n := n) (by omega)
    omega
  · intro h
    rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
    · have := closed_form 4 1 (by norm_num) (by norm_num)
      norm_num at this ⊢; omega
    · have := closed_form n 2 (by norm_num; omega) (by norm_num; omega)
      norm_num at this; omega

lemma sq_le_two_pow (c : ℕ) : c ^ 2 ≤ 2 ^ (c + 1) + 3 * c := by
  induction c with
  | zero => simp
  | succ d ih =>
    have : d < 2 ^ d := Nat.lt_two_pow_self
    have e1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have e2 : 2 ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
    rw [e1] at ih; rw [e2]; nlinarith

theorem minEdges_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n - 5 * n ≤ minEdges n ∧ (minEdges n : ℝ) ≤ n * Real.logb 2 n := by
  obtain ⟨c, h1, h2⟩ := exists_level n
  have h3 := closed_form n c h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcn : 2 ^ c ≤ n := by
    rcases c with _ | d
    · simpa using hn
    · omega
  have hup : (c : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_natCast]
    exact_mod_cast hcn
  have hc2 : c < 2 ^ (c + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hlo : Real.logb 2 n ≤ c + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn0]
    have : n ≤ 2 ^ (c + 2) := by rw [pow_succ 2 (c + 1)]; omega
    exact_mod_cast this
  have hsq := sq_le_two_pow c
  have e1 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
  have e2 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
  rw [e1] at h3; rw [e2] at hsq
  constructor
  · have h4 : 2 * c * n ≤ 2 * minEdges n + 6 * n := by nlinarith
    have h5 : (2 : ℝ) * c * n ≤ 2 * minEdges n + 6 * n := by exact_mod_cast h4
    nlinarith
  · have h4 : minEdges n ≤ c * n := by
      rcases c with _ | d
      · simp at h3 ⊢; omega
      · have : d < 2 ^ d := Nat.lt_two_pow_self
        rw [pow_succ] at h3
        nlinarith
    have h5 : (minEdges n : ℝ) ≤ c * n := by exact_mod_cast h4
    nlinarith

theorem tendsto_minEdges : Filter.Tendsto
    (fun n : ℕ => (minEdges n : ℝ) / (n * Real.logb 2 n)) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun n : ℕ => 1 - 5 / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.const_div_atTop 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hb := minEdges_bounds (n := n) (by omega)
  · rw [le_div_iff₀ (by positivity)]
    have : (1 - 5 / Real.logb 2 (n : ℝ)) * (n * Real.logb 2 n) = n * Real.logb 2 n - 5 * n := by
      field_simp
    rw [this]; exact hb.1
  · rw [div_le_one (by positivity)]; exact hb.2

end A399668
