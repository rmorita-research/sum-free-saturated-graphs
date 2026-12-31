module

public import Mathlib
public import A399668.ExactLower

public section

/-!
# OEIS A399668: graphs attaining the exact lower bound

The construction is due to J. Sponaugle (`jeffsponaugle/Mathpub` on GitHub,
directory `A39966E`), up to the order of the vertices inside a level: here the power of two comes
first. Its vertices are
ordered by level, and the first `n` of them give an optimal graph for every `n`. Here the
vertices are the natural numbers `0, 1, 2, …`; vertex `i` has level `level (i + 1)`. Level `c`
starts with the vertex labelled `2 ^ c` (for `c ≥ 1`), followed by `2 ^ c` vertices labelled
`1, 3, 5, …, 2 ^ (c + 1) - 1`.
-/

namespace A399668
open Finset

/-- Level of vertex `i`. -/
@[expose] noncomputable def lev (i : ℕ) : ℕ := level (i + 1)

/-- Vertex `i` carries a power of two `≥ 2`. -/
@[expose] def IsP (i : ℕ) : Prop := i + 2 = 2 ^ lev i + lev i

/-- Label of vertex `i`. -/
@[expose] noncomputable def lab (i : ℕ) : ℕ :=
  open Classical in if IsP i then 2 ^ lev i else 2 * (i + 1 - 2 ^ lev i - lev i) + 1

/-- Position of the vertex labelled `2 ^ j`; in particular `pow2 0 = 0`. -/
@[expose] def pow2 (j : ℕ) : ℕ := 2 ^ j + j - 2

lemma lev_le_iff {i c : ℕ} : lev i ≤ c ↔ i + 2 ≤ 2 ^ (c + 1) + c := level_le_iff

lemma le_lev {i : ℕ} : i + 2 ≤ 2 ^ (lev i + 1) + lev i := lev_le_iff.1 le_rfl

lemma lev_lower {i : ℕ} : 2 ^ lev i + lev i ≤ i + 2 := by
  rcases h : lev i with _ | c
  · simp
  · have := mt lev_le_iff.2 (show ¬ lev i ≤ c by omega)
    omega

lemma lev_eq {i c : ℕ} (h1 : 2 ^ c + c ≤ i + 2) (h2 : i + 2 ≤ 2 ^ (c + 1) + c) : lev i = c := by
  apply le_antisymm (lev_le_iff.2 h2)
  by_contra h
  have h3 : lev i ≤ c - 1 := by omega
  have h4 := lev_le_iff.1 h3
  have : c - 1 + 1 = c := by omega
  rw [this] at h4
  omega

lemma lab_of_isP {i : ℕ} (h : IsP i) : lab i = 2 ^ lev i := by simp [lab, h]

/-- An odd vertex of level `c` is `2 ^ c + c - 1 + m` with `m < 2 ^ c`, labelled `2 m + 1`. -/
lemma odd_spec {i : ℕ} (h : ¬ IsP i) :
    ∃ m, m < 2 ^ lev i ∧ i + 1 = 2 ^ lev i + lev i + m ∧ lab i = 2 * m + 1 := by
  have h1 := le_lev (i := i)
  have h2 := lev_lower (i := i)
  have h3 : i + 2 ≠ 2 ^ lev i + lev i := h
  rw [pow_succ] at h1
  exact ⟨i + 1 - 2 ^ lev i - lev i, by omega, by omega, by simp [lab, h]⟩

lemma lab_pos (i : ℕ) : 0 < lab i := by
  by_cases h : IsP i
  · rw [lab_of_isP h]; positivity
  · obtain ⟨m, -, -, h⟩ := odd_spec h; omega

lemma lev_pow2 (j : ℕ) : lev (pow2 j) = j := by
  have h := Nat.one_le_two_pow (n := j)
  rcases j with _ | j
  · exact lev_eq (by simp [pow2]) (by simp [pow2])
  · have : 2 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    apply lev_eq <;> simp only [pow2] <;> rw [pow_succ] at * <;> omega

lemma isP_pow2 {j : ℕ} (hj : 1 ≤ j) : IsP (pow2 j) := by
  have h : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  show pow2 j + 2 = 2 ^ lev (pow2 j) + lev (pow2 j)
  rw [lev_pow2]; simp only [pow2]; omega

lemma lev_zero : lev 0 = 0 := lev_pow2 0

lemma not_isP_zero : ¬ IsP 0 := by
  show ¬ (0 + 2 = 2 ^ lev 0 + lev 0); rw [lev_zero]; norm_num

lemma lab_zero : lab 0 = 1 := by
  simp [lab, not_isP_zero, lev_zero]

lemma lab_pow2 (j : ℕ) : lab (pow2 j) = 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact lab_zero
  · rw [lab_of_isP (isP_pow2 hj), lev_pow2]

lemma lev_pos_of_isP {i : ℕ} (h : IsP i) : 1 ≤ lev i := by
  by_contra h0
  have h0 : lev i = 0 := by omega
  have : i + 2 = 2 ^ lev i + lev i := h
  rw [h0] at this; simp at this

lemma isP_eq {i : ℕ} (h : IsP i) : i = pow2 (lev i) := by
  have : i + 2 = 2 ^ lev i + lev i := h
  simp only [pow2]; omega

lemma isP_even {i : ℕ} (h : IsP i) : 2 ∣ lab i := by
  rw [lab_of_isP h]; exact dvd_pow_self 2 (by have := lev_pos_of_isP h; omega)

/-- Adjacency on the natural numbers. -/
@[expose] def Adj0 (i j : ℕ) : Prop :=
  i ≠ j ∧ ((IsP i ∧ IsP j) ∨ (¬ IsP i ∧ ¬ IsP j ∧ lab i = lab j) ∨
    (IsP i ∧ ¬ IsP j ∧ (j = 0 ∨ lab i < lab j)) ∨ (IsP j ∧ ¬ IsP i ∧ (i = 0 ∨ lab j < lab i)))

/-- The optimal graph on `n` vertices. -/
@[expose] def optGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := Adj0 i j
  symm := ⟨by
    rintro i j ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 | h1
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h1))⟩
  loopless := ⟨fun i h => h.1 rfl⟩

@[expose] noncomputable def optLab (n : ℕ) : Fin n → ℕ := fun i => lab i

/-- Lower neighbours are the vertices `pow2 j`: with `1 ≤ j` below an odd label, and with
`j < c` below `2 ^ c`. -/
lemma lower_nbr {i w : ℕ} (h : Adj0 i w) (hlt : lab w < lab i) :
    (IsP w ∧ ¬ IsP i) ∨ (IsP i ∧ w = pow2 (lev w) ∧ lev w < lev i) := by
  obtain ⟨-, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, -⟩
  · refine Or.inr ⟨h1, isP_eq h2, ?_⟩
    rw [lab_of_isP h1, lab_of_isP h2] at hlt
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  · omega
  · subst h3
    exact Or.inr ⟨h1, by rw [lev_zero]; rfl, by rw [lev_zero]; exact lev_pos_of_isP h1⟩
  · omega
  · exact Or.inl ⟨h1, h2⟩

lemma sumFree_opt (n : ℕ) : SumFree (optGraph n) (optLab n) := by
  intro x S hS hcard hsum
  -- all labels in `S` are smaller than that of `x`
  have hlt : ∀ w ∈ S, lab w < lab x := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := exists_mem_ne (by omega : 1 < S.card) w
    have h1 : optLab n w + optLab n v ≤ ∑ w ∈ S, optLab n w := by
      rw [← sum_pair hvw.symm]
      exact sum_le_sum_of_subset (by
        intro a ha; rcases mem_insert.1 ha with rfl | ha
        · exact hw
        · rwa [mem_singleton.1 ha])
    have h2 := lab_pos v
    simp only [optLab] at h1 hsum
    omega
  by_cases hx : IsP x
  · have hmem : ∀ w ∈ S, (w : ℕ) = pow2 (lev w) ∧ lev w < lev x := by
      intro w hw
      rcases lower_nbr (hS w hw) (hlt w hw) with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd hx h
      · exact h
    have hinj : Set.InjOn (fun w : Fin n => lev w) (S : Set (Fin n)) := by
      intro a ha b hb hab
      apply Fin.ext
      have hab : lev a = lev b := hab
      rw [(hmem a ha).1, (hmem b hb).1, hab]
    have h1 : ∑ w ∈ S, optLab n w = ∑ j ∈ S.image (fun w : Fin n => lev w), 2 ^ j := by
      rw [sum_image hinj]
      refine sum_congr rfl fun w hw => ?_
      simp only [optLab]
      conv_lhs => rw [(hmem w hw).1]
      rw [lab_pow2]
    have h2 : ∑ j ∈ S.image (fun w : Fin n => lev w), 2 ^ j ≤ ∑ j ∈ range (lev x), 2 ^ j := by
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (hmem w hw).2
    have h3 : ∑ j ∈ range (lev x), 2 ^ j < 2 ^ lev x := Nat.geomSum_lt (le_refl 2) (by simp)
    have h4 : optLab n x = 2 ^ lev x := lab_of_isP hx
    omega
  · obtain ⟨m, -, -, h1⟩ := odd_spec hx
    have h2 : 2 ∣ ∑ w ∈ S, optLab n w := by
      apply dvd_sum
      intro w hw
      rcases lower_nbr (hS w hw) (hlt w hw) with ⟨h, -⟩ | ⟨h, -⟩
      · exact isP_even h
      · exact absurd h hx
    have h3 : optLab n x = 2 * m + 1 := h1
    omega

/-- A set of old neighbours of `u` that completes `f v` to `f u` breaks sum-freeness. -/
lemma not_sumFree_of_witness {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ} {u v : V}
    (huv : u ≠ v) (S : Finset V) (hne : S.Nonempty) (hv : v ∉ S) (hS : ∀ w ∈ S, G.Adj u w)
    (hsum : f v + ∑ w ∈ S, f w = f u) : ¬ SumFree (G ⊔ SimpleGraph.edge u v) f := by
  intro h
  refine h u (insert v S) ?_ ?_ (by rw [sum_insert hv, hsum])
  · intro w hw
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    rcases mem_insert.1 hw with rfl | hw
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inl (hS w hw)
  · rw [card_insert_of_notMem hv]; have := card_pos.2 hne; omega

/-- The witness: the powers of two in the binary expansion of `f u - f v`. -/
lemma exists_witness {n : ℕ} {u v : Fin n} (hnadj : ¬ Adj0 u v) (hlt : lab v < lab u) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ v ∉ S ∧ (∀ w ∈ S, Adj0 u w) ∧
      lab v + ∑ w ∈ S, optLab n w = lab u := by
  have huv : (u : ℕ) ≠ v := by intro h; rw [h] at hlt; omega
  have hvP : ¬ IsP v := by
    intro hv
    apply hnadj
    refine ⟨huv, ?_⟩
    by_cases hu : IsP u
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, Or.inr hlt⟩))
  obtain ⟨m, -, -, hm⟩ := odd_spec hvP
  set N := lab u - lab v with hN
  set I := N.bitIndices.toFinset with hI
  have hIsum : ∑ j ∈ I, 2 ^ j = N := sum_toFinset_bitIndices_two_pow N
  have hIle : ∀ j ∈ I, 2 ^ j ≤ N := fun j hj =>
    Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hj)
  -- each needed power of two is a vertex before `u`, adjacent to `u` and different from `v`
  have key : ∀ j ∈ I, pow2 j < u ∧ Adj0 u (pow2 j) ∧ pow2 j ≠ v := by
    intro j hj
    have h1 := hIle j hj
    by_cases hu : IsP u
    · rw [lab_of_isP hu] at hN
      have hjl : j < lev u := by
        apply (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1; omega
      have hlt' : pow2 j < u := by
        have h2 : (u : ℕ) + 2 = 2 ^ lev u + lev u := hu
        have h3 := Nat.pow_lt_pow_right (a := 2) (by norm_num) hjl
        simp only [pow2]; have := Nat.one_le_two_pow (n := j); omega
      refine ⟨hlt', ⟨by omega, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact Or.inr (Or.inr (Or.inl ⟨hu, not_isP_zero, Or.inl rfl⟩))
        · exact Or.inl ⟨hu, isP_pow2 hj0⟩
      · intro h
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hnadj ⟨huv, Or.inr (Or.inr (Or.inl ⟨hu, hvP, Or.inl h.symm⟩))⟩
        · exact hvP (h ▸ isP_pow2 hj0)
    · obtain ⟨k, hk1, hk2, hk3⟩ := odd_spec hu
      have hj0 : 1 ≤ j := by
        by_contra h0
        have h0 : j = 0 := by omega
        subst h0
        have h2 := Nat.mem_bitIndices.1 (List.mem_toFinset.1 hj)
        rw [Nat.testBit_zero] at h2
        have : N % 2 = 1 := by simpa using h2
        omega
      have hjl : j ≤ lev u := by
        have : 2 ^ j < 2 ^ (lev u + 1) := by rw [pow_succ]; omega
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 this
        omega
      have hlt' : pow2 j < u := by
        have h3 := Nat.pow_le_pow_right (n := 2) (by norm_num) hjl
        simp only [pow2]; have := Nat.one_le_two_pow (n := j); omega
      refine ⟨hlt', ⟨by omega, ?_⟩, fun h => hvP (h ▸ isP_pow2 hj0)⟩
      refine Or.inr (Or.inr (Or.inr ⟨isP_pow2 hj0, hu, Or.inr ?_⟩))
      rw [lab_pow2]; omega
  let φ : ℕ → Fin n := fun j => if h : pow2 j < n then ⟨pow2 j, h⟩ else u
  have hφ : ∀ j ∈ I, (φ j : ℕ) = pow2 j := by
    intro j hj
    have : pow2 j < n := (key j hj).1.trans u.2
    simp [φ, this]
  have hφinj : Set.InjOn φ (I : Set ℕ) := by
    intro a ha b hb h
    have h' : pow2 a = pow2 b := by rw [← hφ a ha, ← hφ b hb, h]
    rw [← lev_pow2 a, h', lev_pow2]
  refine ⟨I.image φ, ?_, ?_, ?_, ?_⟩
  · rw [image_nonempty, ← ne_empty_iff_nonempty]
    intro h; rw [h] at hIsum; simp at hIsum; omega
  · intro h
    obtain ⟨j, hj, h⟩ := mem_image.1 h
    exact (key j hj).2.2 (by rw [← hφ j hj, h])
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    rw [hφ j hj]; exact (key j hj).2.1
  · rw [sum_image hφinj]
    have : ∑ j ∈ I, optLab n (φ j) = ∑ j ∈ I, 2 ^ j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [optLab]; rw [hφ j hj, lab_pow2]
    rw [this, hIsum]; omega

lemma saturated_opt (n : ℕ) : Saturated (optGraph n) (optLab n) := by
  intro u v huv hnadj
  have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  rcases Nat.lt_trichotomy (lab v) (lab u) with h | h | h
  · obtain ⟨S, h1, h2, h3, h4⟩ := exists_witness hnadj h
    exact not_sumFree_of_witness huv S h1 h2 h3 h4
  · exfalso
    apply hnadj
    refine ⟨huv', ?_⟩
    by_cases hu : IsP u <;> by_cases hv : IsP v
    · exact Or.inl ⟨hu, hv⟩
    · obtain ⟨m, -, -, hm⟩ := odd_spec hv
      have := isP_even hu; omega
    · obtain ⟨m, -, -, hm⟩ := odd_spec hu
      have := isP_even hv; omega
    · exact Or.inr (Or.inl ⟨hu, hv, h.symm⟩)
  · obtain ⟨S, h1, h2, h3, h4⟩ := exists_witness (fun h' => hnadj ((optGraph n).symm.symm _ _ h')) h
    rw [SimpleGraph.edge_comm]
    exact not_sumFree_of_witness huv.symm S h1 h2 h3 h4

/-- Vertex `i` has at most `lev i` earlier neighbours. -/
lemma card_back_opt (n : ℕ) [DecidableRel (optGraph n).Adj] (i : Fin n) :
    (back (optGraph n) (optLab n) (fun j => (j : ℕ)) i).card ≤ lev i := by
  classical
  -- send `2 ^ j` to `j` or `j - 1`, and an earlier copy of the label of `i` to its level
  let φ : Fin n → ℕ := fun w => if IsP i then lev w else if IsP w then lev w - 1 else lev w
  rw [← card_range (lev i)]
  refine card_le_card_of_injOn φ ?_ ?_
  · intro w hw
    obtain ⟨-, hadj, h⟩ := mem_filter.1 (mem_coe.1 hw)
    simp only [optLab] at h
    simp only [coe_range, Set.mem_Iio, φ]
    rcases h with h | ⟨h, hidx⟩
    · rcases lower_nbr hadj h with ⟨h1, h2⟩ | ⟨h1, -, h2⟩
      · simp only [h2, h1, ite_true, ite_false]
        obtain ⟨m, hm, -, hl⟩ := odd_spec h2
        rw [lab_of_isP h1, hl] at h
        have h3 : 2 ^ lev w < 2 ^ (lev i + 1) := by rw [pow_succ]; omega
        have h4 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 h3
        have := lev_pos_of_isP h1
        omega
      · simp only [h1, ite_true]; exact h2
    · by_cases hi : IsP i
      · by_cases hwP : IsP w
        · rw [lab_of_isP hi, lab_of_isP hwP] at h
          have := Nat.pow_right_injective (le_refl 2) h
          have h1 := isP_eq hi; have h2 := isP_eq hwP
          rw [this] at h2; omega
        · obtain ⟨m, -, -, hm⟩ := odd_spec hwP
          have := isP_even hi; omega
      · by_cases hwP : IsP w
        · obtain ⟨m, -, -, hm⟩ := odd_spec hi
          have := isP_even hwP; omega
        · simp only [hi, hwP, ite_false]
          obtain ⟨m, hm, h1, h2⟩ := odd_spec hi
          obtain ⟨k, hk, h3, h4⟩ := odd_spec hwP
          by_contra hge
          have h5 : lev i ≤ lev w := by omega
          have := Nat.pow_le_pow_right (n := 2) (by norm_num) h5
          omega
  · -- injectivity
    intro a ha b hb hab
    apply Fin.ext
    obtain ⟨-, hadja, h1⟩ := mem_filter.1 (mem_coe.1 ha)
    obtain ⟨-, hadjb, h2⟩ := mem_filter.1 (mem_coe.1 hb)
    simp only [optLab] at h1 h2
    simp only [φ] at hab
    -- description of an earlier neighbour
    have desc : ∀ w : Fin n, Adj0 i w → (lab w < lab i ∨ (lab w = lab i ∧ (w : ℕ) < i)) →
        (IsP i ∧ (w : ℕ) = pow2 (lev w)) ∨ (¬ IsP i ∧ IsP w ∧ lab w < lab i) ∨
        (¬ IsP i ∧ ¬ IsP w ∧ lab w = lab i) := by
      intro w hadj h
      rcases h with h | ⟨h, hidx⟩
      · rcases lower_nbr hadj h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h⟩)
        · exact Or.inl ⟨h1, h2⟩
      · by_cases hi : IsP i <;> by_cases hwP : IsP w
        · exact Or.inl ⟨hi, isP_eq hwP⟩
        · obtain ⟨m, -, -, hm⟩ := odd_spec hwP
          have := isP_even hi; omega
        · obtain ⟨m, -, -, hm⟩ := odd_spec hi
          have := isP_even hwP; omega
        · exact Or.inr (Or.inr ⟨hi, hwP, h⟩)
    -- an odd vertex with the same label as `i` has level at least that of any smaller power
    have cross : ∀ v w : Fin n, IsP v → lab v < lab i → ¬ IsP w → lab w = lab i →
        lev v - 1 < lev w := by
      intro v w hv hvi hw hwi
      obtain ⟨m, hm, -, hl⟩ := odd_spec hw
      rw [lab_of_isP hv, ← hwi, hl] at hvi
      have h3 : 2 ^ lev v < 2 ^ (lev w + 1) := by rw [pow_succ]; omega
      have h4 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 h3
      have := lev_pos_of_isP hv
      omega
    rcases desc a hadja h1 with ⟨hi, ha'⟩ | ⟨hi, haP, hal⟩ | ⟨hi, haP, hal⟩ <;>
    rcases desc b hadjb h2 with ⟨hi', hb'⟩ | ⟨hi', hbP, hbl⟩ | ⟨hi', hbP, hbl⟩ <;>
    try first
      | exact absurd hi hi'
      | exact absurd hi' hi
    · simp only [hi, ite_true] at hab; rw [ha', hb', hab]
    · simp only [hi, haP, hbP, ite_true, ite_false] at hab
      have := lev_pos_of_isP haP; have := lev_pos_of_isP hbP
      rw [isP_eq haP, isP_eq hbP, show lev a = lev b by omega]
    · simp only [hi, haP, hbP, ite_true, ite_false] at hab
      have := cross a b haP hal hbP hbl; omega
    · simp only [hi, haP, hbP, ite_true, ite_false] at hab
      have := cross b a hbP hbl haP hal; omega
    · simp only [hi, haP, hbP, ite_false] at hab
      obtain ⟨m, -, h3, h4⟩ := odd_spec haP
      obtain ⟨k, -, h5, h6⟩ := odd_spec hbP
      rw [hab] at h3; omega

/-- **The construction has at most the required number of edges.** -/
theorem edges_opt_le (n : ℕ) [DecidableRel (optGraph n).Adj] :
    (optGraph n).edgeFinset.card ≤ ∑ r ∈ Icc 1 n, level r := by
  rw [← sum_back (f := optLab n) (fun j : Fin n => (j : ℕ)) (fun a b h => Fin.ext h)]
  refine (sum_le_sum fun i _ => card_back_opt n i).trans (le_of_eq ?_)
  rw [Fin.sum_univ_eq_sum_range (fun i => lev i) n, range_eq_Ico]
  exact sum_Ico_add' (fun r => level r) 0 n 1

end A399668
