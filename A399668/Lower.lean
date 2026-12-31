module

public import Mathlib

public section

/-!
# OEIS A399668: sum-free edge-saturated graphs — core lemmas of the lower bound
-/

namespace A399668
open Finset

variable {V : Type*} [DecidableEq V]

/-- `f` is sum-free on `G`: no vertex label is the sum of the labels of two or more distinct
neighbours. -/
@[expose] def SumFree (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ (x : V) (S : Finset V), (∀ w ∈ S, G.Adj x w) → 2 ≤ S.card → ∑ w ∈ S, f w ≠ f x

/-- Adding any missing edge destroys sum-freeness. -/
@[expose] def Saturated (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ SumFree (G ⊔ SimpleGraph.edge u v) f

variable {G : SimpleGraph V} {f : V → ℕ}

/-- Core step: if adding `uv` breaks sum-freeness at a vertex, it is at `u` or `v`, and the
witness set contains the other endpoint. -/
lemma break_witness (hsf : SumFree G f) (hsat : Saturated G f) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    ∃ x y, ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ ∃ S : Finset V, S.Nonempty ∧
      (∀ w ∈ S, G.Adj x w) ∧ ∑ w ∈ S, f w + f y = f x := by
  have h := hsat u v huv hnadj
  simp only [SumFree, not_forall, not_not] at h
  obtain ⟨x, S, hadj, hcard, hsum⟩ := h
  have hadj' : ∀ w ∈ S, G.Adj x w ∨ (s(x, w) = s(u, v) ∧ x ≠ w) := by
    intro w hw
    have := hadj w hw
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at this
    rcases this with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right; refine ⟨?_, h2⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  -- is there an element of `S` reached only through the new edge?
  by_cases hall : ∀ w ∈ S, G.Adj x w
  · exact absurd hsum (hsf x S hall hcard)
  push Not at hall
  obtain ⟨y, hyS, hy⟩ := hall
  have hy' := (hadj' y hyS).resolve_left hy
  obtain ⟨he, hxy⟩ := hy'
  -- `{x, y} = {u, v}`
  have hxyuv : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    rcases Sym2.eq_iff.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨x, y, hxyuv, S.erase y, ?_, ?_, ?_⟩
  · rw [← card_pos, card_erase_of_mem hyS]; omega
  · intro w hw
    have hwy := ne_of_mem_erase hw
    rcases hadj' w (mem_of_mem_erase hw) with h | ⟨h1, _⟩
    · exact h
    · exfalso
      have : w = y := by
        have h2 := he.trans h1.symm
        rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨_, h4⟩
        · exact h.symm
        · exact absurd h4.symm hxy
      exact hwy this
  · rw [sum_erase_add _ _ hyS, hsum]

/-- **Lemma 2.** Distinct vertices with equal labels are adjacent. -/
lemma adj_of_eq (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v)
    {u v : V} (huv : u ≠ v) (heq : f u = f v) : G.Adj u v := by
  by_contra hnadj
  obtain ⟨x, y, hxy, S, hne, -, hsum⟩ := break_witness hsf hsat huv hnadj
  obtain ⟨w, hw⟩ := hne
  have : f w ≤ ∑ w ∈ S, f w := single_le_sum (fun _ _ => Nat.zero_le _) hw
  have := hpos w
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **Lemma 1.** If `u, v` are non-adjacent and `f v < f u`, then `f u - f v` is a nonempty
subset sum of the labels of the neighbours of `u` with smaller labels. -/
lemma diff_subset_sum (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (hlt : f v < f u) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ w ∈ S, G.Adj u w ∧ f w < f u) ∧
      ∑ w ∈ S, f w + f v = f u := by
  obtain ⟨x, y, hxy, S, hne, hadj, hsum⟩ := break_witness hsf hsat huv hnadj
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨S, hne, fun w hw => ⟨hadj w hw, ?_⟩, hsum⟩
    have : f w ≤ ∑ w ∈ S, f w := single_le_sum (fun _ _ => Nat.zero_le _) hw
    have := hpos y; omega
  · exfalso
    obtain ⟨w, hw⟩ := hne
    have : f w ≤ ∑ w ∈ S, f w := single_le_sum (fun _ _ => Nat.zero_le _) hw
    have := hpos w; omega

/-- **Lemma 3.** Let `D` be the set of neighbours of `u` with smaller label and `d = |D|`.
Then the number of distinct labels smaller than `f u` is at most `d + 2^d - 1`. -/
theorem card_smaller_labels_le [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) (u : V) :
    let D := univ.filter (fun w => G.Adj u w ∧ f w < f u)
    ((univ.filter (fun w => f w < f u)).image f).card + 1 ≤ D.card + 2 ^ D.card := by
  intro D
  set L := (univ.filter (fun w => f w < f u)).image f
  have hsub : L ⊆ D.image f ∪ ((D.powerset.filter Finset.Nonempty).image
      (fun S => f u - ∑ w ∈ S, f w)) := by
    intro ℓ hℓ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hℓ
    have hvlt : f v < f u := (mem_filter.1 hv).2
    by_cases hD : ∃ w ∈ D, f w = f v
    · obtain ⟨w, hw, hwv⟩ := hD
      exact mem_union_left _ (mem_image.2 ⟨w, hw, hwv⟩)
    · push Not at hD
      have huv : u ≠ v := by rintro rfl; omega
      have hnadj : ¬ G.Adj u v := fun h =>
        hD v (mem_filter.2 ⟨mem_univ _, h, hvlt⟩) rfl
      obtain ⟨S, hne, hS, hsum⟩ := diff_subset_sum hsf hsat hpos huv hnadj hvlt
      refine mem_union_right _ (mem_image.2 ⟨S, mem_filter.2 ⟨?_, hne⟩, by omega⟩)
      exact mem_powerset.2 fun w hw => mem_filter.2 ⟨mem_univ _, hS w hw⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (D.image f) ((D.powerset.filter Finset.Nonempty).image
      (fun S => f u - ∑ w ∈ S, f w))
  have h3 : (D.image f).card ≤ D.card := card_image_le
  have h4 : ((D.powerset.filter Finset.Nonempty).image
      (fun S => f u - ∑ w ∈ S, f w)).card + 1 ≤ 2 ^ D.card := by
    have := (card_image_le (s := D.powerset.filter Finset.Nonempty)
      (f := fun S => f u - ∑ w ∈ S, f w))
    have h5 : (D.powerset.filter Finset.Nonempty).card + 1 = 2 ^ D.card := by
      have h6 : D.powerset.filter Finset.Nonempty = D.powerset.erase ∅ := by
        ext S; simp only [mem_filter, mem_erase, mem_powerset, ← ne_empty_iff_nonempty]; tauto
      rw [h6, card_erase_of_mem (empty_mem_powerset D), card_powerset]
      have := Nat.one_le_two_pow (n := D.card)
      omega
    omega
  omega

/-- **Degree bound.** `deg u ≥ (c(u) - 1) + d⁻(u)`: the other vertices with the same label
(all adjacent by Lemma 2) and the neighbours with smaller labels are disjoint sets of
neighbours. -/
theorem degree_ge [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) (u : V) :
    (univ.filter (fun w => w ≠ u ∧ f w = f u)).card +
      (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card ≤ G.degree u := by
  rw [← card_union_of_disjoint]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw
    rw [mem_union, mem_filter, mem_filter] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with ⟨-, hne, heq⟩ | ⟨-, hadj, -⟩
    · exact adj_of_eq hsf hsat hpos (Ne.symm hne) heq.symm
    · exact hadj
  · rw [disjoint_filter]
    rintro w - ⟨-, heq⟩ ⟨-, hlt⟩
    omega

/-- A finset of naturals in which every element has fewer than `M` smaller elements has at
most `M` elements (look at its maximum). -/
lemma card_le_of_few_smaller (S : Finset ℕ) (M : ℕ)
    (h : ∀ x ∈ S, (S.filter (· < x)).card < M) : S.card ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hx := h _ (S.max'_mem hne)
    have : S.filter (· < S.max' hne) = S.erase (S.max' hne) := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, hlt⟩; exact ⟨ne_of_lt hlt, hy⟩
      · rintro ⟨hne', hy⟩; exact ⟨hy, lt_of_le_of_ne (S.le_max' y hy) hne'⟩
    rw [this, card_erase_of_mem (S.max'_mem hne)] at hx
    omega

/-- **Key counting lemma.** For any threshold `D`, at most `(D + 2^D) * D` vertices have
degree `< D`, hence `(n - (D + 2^D) * D) * D ≤ 2 |E|`. -/
theorem key_bound [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) (D : ℕ) :
    (Fintype.card V - (D + 2 ^ D) * D) * D ≤ 2 * G.edgeFinset.card := by
  set M := D + 2 ^ D
  set n := Fintype.card V
  set Lo := univ.filter (fun u => G.degree u < D)
  have hj : ∀ u ∈ Lo, ((univ.filter (fun w => f w < f u)).image f).card < M := by
    intro u hu
    have hdeg : G.degree u < D := (mem_filter.1 hu).2
    have h1 := card_smaller_labels_le hsf hsat hpos u
    have h2 := degree_ge hsf hsat hpos u
    simp only at h1
    set d := (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card
    have hd : d < D := by omega
    have : 2 ^ d < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) hd
    omega
  have himg : (Lo.image f).card ≤ M := by
    apply card_le_of_few_smaller
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    refine lt_of_le_of_lt (card_le_card ?_) (hj u hu)
    intro y hy
    obtain ⟨hyimg, hylt⟩ := mem_filter.1 hy
    obtain ⟨w, -, rfl⟩ := mem_image.1 hyimg
    exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, hylt⟩, rfl⟩
  have hfib : ∀ ℓ ∈ Lo.image f, (Lo.filter (fun u => f u = ℓ)).card ≤ D := by
    intro ℓ hℓ
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hℓ
    have hdeg : G.degree u < D := (mem_filter.1 hu).2
    have h2 := degree_ge hsf hsat hpos u
    have hsub : Lo.filter (fun w => f w = f u) ⊆
        insert u (univ.filter (fun w => w ≠ u ∧ f w = f u)) := by
      intro w hw
      by_cases hwu : w = u
      · exact hwu ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hwu, (mem_filter.1 hw).2⟩)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  have hLo : Lo.card ≤ M * D := by
    calc Lo.card = ∑ ℓ ∈ Lo.image f, (Lo.filter (fun u => f u = ℓ)).card :=
          card_eq_sum_card_image f Lo
      _ ≤ ∑ _ℓ ∈ Lo.image f, D := sum_le_sum hfib
      _ = (Lo.image f).card * D := by rw [sum_const, smul_eq_mul]
      _ ≤ M * D := Nat.mul_le_mul_right _ himg
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hHi : n - M * D ≤ (univ.filter (fun u => ¬ G.degree u < D)).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun u => G.degree u < D)
    rw [card_univ] at this
    have hLoeq : Lo.card = (univ.filter fun u => G.degree u < D).card := rfl
    set P := M * D
    omega
  calc (n - M * D) * D ≤ (univ.filter (fun u => ¬ G.degree u < D)).card * D :=
        Nat.mul_le_mul_right _ hHi
    _ = ∑ _u ∈ univ.filter (fun u => ¬ G.degree u < D), D := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ univ.filter (fun u => ¬ G.degree u < D), G.degree u :=
        sum_le_sum fun u hu => by have := (mem_filter.1 hu).2; omega
    _ ≤ ∑ u, G.degree u := sum_le_sum_of_subset (filter_subset _ _)

/-- **Main theorem (superlinearity).** For every `K` there is `N` such that every sum-free
edge-saturated labelled graph on `n ≥ N` vertices has at least `K * n` edges.
In particular `A399668(n) / n → ∞`. -/
theorem superlinear (K : ℕ) : ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → ℕ),
    SumFree H g → Saturated H g → (∀ v, 0 < g v) → N ≤ Fintype.card W →
    K * Fintype.card W ≤ H.edgeFinset.card := by
  set D := 4 * K + 1
  set M := D + 2 ^ D
  refine ⟨2 * (M * D), fun W _ _ H _ g hsf hsat hpos hN => ?_⟩
  have hk := key_bound hsf hsat hpos D
  set n := Fintype.card W
  set P := M * D
  set j := n - P
  have hn2 : n ≤ 2 * j := by omega
  have hjD : 4 * K * j ≤ j * D := by
    have : j * D = 4 * K * j + j := by simp only [D]; ring
    omega
  have : K * n ≤ 2 * K * j := by
    have := Nat.mul_le_mul_left K hn2; linarith
  have h4 : 4 * K * j = 2 * (2 * K * j) := by ring
  omega

/-- **`n log n` lower bound.** With `L = ⌊log₂ n⌋`, every sum-free edge-saturated labelled
graph on `n` vertices has `4 |E| ≥ n (⌊L/2⌋ - 1)`; hence `A399668(n) ≥ n (log₂ n - 4) / 8`. -/
theorem nlogn_bound [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) :
    Fintype.card V * (Nat.log 2 (Fintype.card V) / 2 - 1) ≤ 4 * G.edgeFinset.card := by
  set n := Fintype.card V
  set D := Nat.log 2 n / 2 - 1
  have hk := key_bound hsf hsat hpos D
  rcases Nat.eq_zero_or_pos D with hD | hD
  · rw [hD]; simp
  -- `2^(2D+2) ≤ 2^L ≤ n`
  have hL : 2 * D + 2 ≤ Nat.log 2 n := by omega
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hL; simp at hL
  have h2L : 2 ^ (2 * D + 2) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hL).trans (Nat.pow_log_le_self 2 hn0)
  have hDle : D ≤ 2 ^ D := (Nat.lt_two_pow_self).le
  -- low vertices: (D + 2^D) D ≤ 2 * 2^D * 2^D = 2^(2D+1) ≤ n / 2
  have hMD : 2 * ((D + 2 ^ D) * D) ≤ n := by
    have e : 2 ^ (2 * D + 2) = 4 * (2 ^ D * 2 ^ D) := by ring
    have : (D + 2 ^ D) * D ≤ 2 * 2 ^ D * 2 ^ D := by nlinarith
    have e2 : 2 * 2 ^ D * 2 ^ D = 2 * (2 ^ D * 2 ^ D) := by ring
    omega
  set P := (D + 2 ^ D) * D
  set j := n - P
  have hn2 : n ≤ 2 * j := by omega
  have : n * D ≤ 2 * (j * D) := by nlinarith
  omega

/-! ### The linear bound `2|E| ≥ 5n - 52`, giving `A399668(n) > 2n - 5` for `n ≥ 43` -/

/-- Minimal number of smaller-label neighbours forced at rank `j` (capped at 5):
the least `d` with `j + 1 ≤ d + 2^d`. -/
@[expose] def hm (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ 2 then 1 else if j ≤ 5 then 2 else if j ≤ 10 then 3
  else if j ≤ 19 then 4 else 5

/-- Weight budget of a label class whose rank forces `h` lower neighbours. -/
@[expose] def β (h : ℕ) : ℕ :=
  if h = 0 then 9 else if h = 1 then 6 else if h = 2 then 4 else if h = 3 then 2
  else if h = 4 then 1 else 0

lemma hm_le {j d : ℕ} (h : j + 1 ≤ d + 2 ^ d) (hd : d ≤ 4) : hm j ≤ d := by
  interval_cases d <;> simp only [hm] <;> norm_num at h <;> split_ifs <;> omega

lemma class_weight (c h : ℕ) : c * (6 - (c + h)) ≤ β h := by
  rcases Nat.lt_or_ge c 7 with hc | hc
  · rcases Nat.lt_or_ge h 5 with hh | hh
    · interval_cases c <;> interval_cases h <;> simp [β]
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · simp [h0]
      · have : 6 - (c + h) = 0 := by omega
        simp [this]
  · have : 6 - (c + h) = 0 := by omega
    simp [this]

lemma sum_β_hm : ∑ j ∈ range 20, β (hm j) = 52 := by decide

theorem linear_bound [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) :
    5 * Fintype.card V ≤ 2 * G.edgeFinset.card + 52 := by
  classical
  -- notation
  set Lset := univ.image f with hLset
  let rk : ℕ → ℕ := fun ℓ => (Lset.filter (· < ℓ)).card
  let c : V → ℕ := fun u => (univ.filter (fun w => f w = f u)).card
  let d : V → ℕ := fun u => (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card
  let w : V → ℕ := fun u => 6 - (c u + d u)
  -- rank of `f u` equals the number of smaller label values
  have hrk : ∀ u, rk (f u) = ((univ.filter (fun x => f x < f u)).image f).card := by
    intro u
    show (Lset.filter (· < f u)).card = _
    congr 1; ext ℓ; simp only [hLset, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, h, rfl⟩
    · rintro ⟨a, h, rfl⟩; exact ⟨⟨a, rfl⟩, h⟩
  -- per-vertex: deg u + w u ≥ 5
  have hA : ∀ u, 5 ≤ G.degree u + w u := by
    intro u
    have h2 := degree_ge hsf hsat hpos u
    have hc : c u = (univ.filter (fun x => x ≠ u ∧ f x = f u)).card + 1 := by
      have : univ.filter (fun x => f x = f u) =
          insert u (univ.filter (fun x => x ≠ u ∧ f x = f u)) := by
        ext x; by_cases hx : x = u <;> simp [hx]
      simp only [c]; rw [this, card_insert_of_notMem (by simp)]
    have hdu : d u = (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card := rfl
    simp only [w]; omega
  -- per-vertex: w u ≤ 6 - (c u + hm (rank))
  have hB : ∀ u, w u ≤ 6 - (c u + hm (rk (f u))) := by
    intro u
    have h1 := card_smaller_labels_le hsf hsat hpos u
    simp only at h1
    rw [← hrk] at h1
    have hdu : d u = (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card := rfl
    rw [← hdu] at h1
    simp only [w]
    rcases Nat.lt_or_ge (d u) 5 with hd | hd
    · have := hm_le h1 (by omega); omega
    · have hcu : 1 ≤ c u := card_pos.2 ⟨u, by simp⟩
      omega
  -- per-class sum bound
  have hC : ∀ ℓ ∈ Lset, ∑ u ∈ univ.filter (fun u => f u = ℓ), w u ≤ β (hm (rk ℓ)) := by
    intro ℓ hℓ
    have hcl : ∀ u ∈ univ.filter (fun u => f u = ℓ), c u = (univ.filter (fun u => f u = ℓ)).card := by
      intro u hu
      show (univ.filter (fun w => f w = f u)).card = _
      rw [(mem_filter.1 hu).2]
    calc ∑ u ∈ univ.filter (fun u => f u = ℓ), w u
        ≤ ∑ _u ∈ univ.filter (fun u => f u = ℓ),
            (6 - ((univ.filter (fun u => f u = ℓ)).card + hm (rk ℓ))) := by
          apply sum_le_sum; intro u hu
          have := hB u; rw [hcl u hu, (mem_filter.1 hu).2] at this; exact this
      _ = _ := by rw [sum_const, smul_eq_mul]
      _ ≤ β (hm (rk ℓ)) := class_weight _ _
  -- rank is injective on label values
  have hinj : Set.InjOn rk (Lset : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : rk a < rk b := by
        apply card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
        · have := hsub (mem_filter.2 ⟨ha, h⟩); simp at this
      omega
    · have : rk b < rk a := by
        apply card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
        · have := hsub (mem_filter.2 ⟨hb, h⟩); simp at this
      omega
  have hβ0 : ∀ j, 20 ≤ j → β (hm j) = 0 := by
    intro j hj; simp only [hm, β]; split_ifs <;> omega
  -- total weight ≤ 52
  have hW : ∑ u, w u ≤ 52 := by
    calc ∑ u, w u = ∑ ℓ ∈ Lset, ∑ u ∈ univ.filter (fun u => f u = ℓ), w u :=
          (sum_fiberwise_of_maps_to (fun u _ => mem_image_of_mem f (mem_univ u)) w).symm
      _ ≤ ∑ ℓ ∈ Lset, β (hm (rk ℓ)) := sum_le_sum hC
      _ = ∑ j ∈ Lset.image rk, β (hm j) := by rw [sum_image hinj]
      _ = ∑ j ∈ (Lset.image rk).filter (· < 20), β (hm j) := by
          rw [sum_filter]; apply sum_congr rfl; intro j _
          split_ifs with h
          · rfl
          · rw [hβ0 j (by omega)]
      _ ≤ ∑ j ∈ range 20, β (hm j) := by
          apply sum_le_sum_of_subset
          intro j hj; simp only [mem_filter] at hj; exact mem_range.2 hj.2
      _ = 52 := sum_β_hm
  have hD : ∑ u : V, 5 ≤ ∑ u, G.degree u + ∑ u, w u := by
    rw [← sum_add_distrib]; exact sum_le_sum fun u _ => hA u
  rw [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hD
  omega

/-- **Corollary.** For `n ≥ 43`, every sum-free edge-saturated labelled graph on `n` vertices
has more than `2n - 5` edges, so `A399668(n) ≠ 2n - 5`. -/
theorem gt_two_n_sub_five [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v)
    (hn : 43 ≤ Fintype.card V) : 2 * Fintype.card V - 5 < G.edgeFinset.card := by
  have := linear_bound hsf hsat hpos
  omega

end A399668
