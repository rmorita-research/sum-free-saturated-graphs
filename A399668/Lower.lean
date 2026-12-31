module

public import Mathlib

public section

/-!
# OEIS A399668: sum-free edge-saturated graphs — basic lemmas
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

/-- Distinct vertices with equal labels are adjacent. -/
lemma adj_of_eq (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v)
    {u v : V} (huv : u ≠ v) (heq : f u = f v) : G.Adj u v := by
  by_contra hnadj
  obtain ⟨x, y, hxy, S, hne, -, hsum⟩ := break_witness hsf hsat huv hnadj
  obtain ⟨w, hw⟩ := hne
  have : f w ≤ ∑ w ∈ S, f w := single_le_sum (fun _ _ => Nat.zero_le _) hw
  have := hpos w
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- If `u, v` are non-adjacent and `f v < f u`, then `f u - f v` is a nonempty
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

/-- Let `D` be the set of neighbours of `u` with smaller label and `d = |D|`.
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

end A399668
