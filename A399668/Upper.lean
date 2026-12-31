module

public import A399668.Lower

public section

/-!
# OEIS A399668 — upper bound construction: `A399668(n) ≤ (⌊log₂ n⌋ + 2) n` for `n ≥ 4`
Vertices: the powers of two `1, 2, …, 2^k` and the odd numbers `3, 5, …, 2m+1`, labelled by
themselves. Powers of two form a clique; each odd number is joined to the powers `2^i` with
`2 ≤ 2^i < x`.
-/

namespace A399668
open Finset

@[expose] def IsP (x : ℕ) : Prop := ∃ i, x = 2 ^ i

lemma IsP.eq_one_of_odd {x : ℕ} (hx : IsP x) (ho : Odd x) : x = 1 := by
  obtain ⟨i, rfl⟩ := hx
  cases i with
  | zero => rfl
  | succ i =>
    exfalso
    have : Even (2 ^ (i + 1)) := (Nat.even_pow' (by omega)).2 even_two
    exact (Nat.not_even_iff_odd.2 ho) this

lemma IsP.two_le {x : ℕ} (hx : IsP x) (h1 : x ≠ 1) : 2 ≤ x := by
  obtain ⟨a, rfl⟩ := hx
  cases a with
  | zero => simp at h1
  | succ a => have := Nat.one_lt_two_pow (n := a + 1) (by omega); omega

lemma IsP.even {x : ℕ} (hx : IsP x) (h2 : 2 ≤ x) : Even x := by
  rcases Nat.even_or_odd x with h | h
  · exact h
  · have := hx.eq_one_of_odd h; omega

@[expose] def adjN (x y : ℕ) : Prop :=
  x ≠ y ∧ ((IsP x ∧ IsP y) ∨ (Odd x ∧ 3 ≤ x ∧ IsP y ∧ 2 ≤ y ∧ y < x) ∨
    (Odd y ∧ 3 ≤ y ∧ IsP x ∧ 2 ≤ x ∧ x < y))

lemma adjN_symm {x y : ℕ} (h : adjN x y) : adjN y x := by
  obtain ⟨hne, h⟩ := h
  refine ⟨hne.symm, ?_⟩
  rcases h with ⟨a, b⟩ | h | h
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

@[expose] def Sset (k m : ℕ) : Finset ℕ :=
  (range (k + 1)).image (2 ^ ·) ∪ (Icc 1 m).image (fun i => 2 * i + 1)

@[expose] def consG (k m : ℕ) : SimpleGraph {x // x ∈ Sset k m} where
  Adj a b := adjN a.1 b.1
  symm := ⟨fun _ _ h => adjN_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mem_Sset {k m x : ℕ} : x ∈ Sset k m ↔ (∃ i ≤ k, x = 2 ^ i) ∨ (∃ i, 1 ≤ i ∧ i ≤ m ∧ x = 2 * i + 1) := by
  simp only [Sset, mem_union, mem_image, mem_range, mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨i, by omega, rfl⟩
    · exact Or.inr ⟨i, h1, h2, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, h1, h2, rfl⟩)
    · exact Or.inl ⟨i, by omega, rfl⟩
    · exact Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩

lemma pos_of_mem_Sset {k m x : ℕ} (hx : x ∈ Sset k m) : 0 < x := by
  rcases mem_Sset.1 hx with ⟨i, -, rfl⟩ | ⟨i, -, -, rfl⟩
  · exact Nat.two_pow_pos i
  · omega

lemma geom2 (a : ℕ) : ∑ j ∈ range a, 2 ^ j + 1 = 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, pow_succ]; omega

lemma consG_sumFree (k m : ℕ) : SumFree (consG k m) Subtype.val := by
  intro x T hadj hcard hsum
  -- every element of `T` is below `x`
  have hlt : ∀ w ∈ T, w.1 < x.1 := by
    intro w hw
    have hne : w.1 ≠ x.1 := fun h => (hadj w hw).1 h.symm
    by_contra hge
    have : w.1 ≤ ∑ w ∈ T, w.1 := single_le_sum (fun _ _ => Nat.zero_le _) hw
    omega
  rcases mem_Sset.1 x.2 with ⟨a, -, hxa⟩ | ⟨i, hi1, -, hxi⟩
  · -- `x = 2^a`: all elements of `T` are smaller powers of two
    have hsub : T.map (Function.Embedding.subtype _) ⊆ (range a).image (2 ^ ·) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      have hwx := hlt w hw
      obtain ⟨-, h⟩ := hadj w hw
      rcases h with ⟨-, ⟨j, hj⟩⟩ | ⟨ho, h3, -⟩ | ⟨-, -, -, -, hxw⟩
      · refine mem_image.2 ⟨j, mem_range.2 ?_, hj.symm⟩
        rw [hj, hxa] at hwx
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 hwx
      · exfalso; have := (show IsP x.1 from ⟨a, hxa⟩).eq_one_of_odd ho; omega
      · omega
    have : ∑ w ∈ T, w.1 ≤ ∑ j ∈ range a, 2 ^ j := by
      calc ∑ w ∈ T, w.1 = ∑ y ∈ T.map (Function.Embedding.subtype _), y := by rw [sum_map]; rfl
        _ ≤ ∑ y ∈ (range a).image (2 ^ ·), y := sum_le_sum_of_subset hsub
        _ = ∑ j ∈ range a, 2 ^ j := by
            rw [sum_image]; intro p _ q _ h; exact Nat.pow_right_injective (le_refl 2) h
    have := geom2 a
    omega
  · -- `x` odd `≥ 3`: all elements of `T` are even
    have hxo : Odd x.1 := ⟨i, by omega⟩
    have hev : ∀ w ∈ T, Even w.1 := by
      intro w hw
      obtain ⟨-, h⟩ := hadj w hw
      rcases h with ⟨hp, -⟩ | ⟨-, -, hp, h2, -⟩ | ⟨-, -, hp, -, -⟩
      · exfalso; have := hp.eq_one_of_odd hxo; omega
      · exact hp.even h2
      · exfalso; have := hp.eq_one_of_odd hxo; omega
    have : Even (∑ w ∈ T, w.1) := Finset.even_sum _ hev
    rw [hsum] at this
    exact (Nat.not_even_iff_odd.2 hxo) this

/-- Witness lemma: if `y < x` and every binary digit `2^i` of `x - y` is a vertex adjacent to
`x` (and different from `y`), then adding the edge `xy` breaks sum-freeness at `x`. -/
lemma not_sumFree_of_bits {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (val : W → ℕ) (hval : Function.Injective val) (x y : W) (hxy : val y < val x)
    (hbits : ∀ i ∈ (val x - val y).bitIndices, ∃ w, val w = 2 ^ i ∧ H.Adj x w)
    (hy : ∀ i ∈ (val x - val y).bitIndices, val y ≠ 2 ^ i) (hxy' : x ≠ y) :
    ¬ SumFree (H ⊔ SimpleGraph.edge x y) val := by
  classical
  set e := val x - val y
  set Tb := univ.filter (fun w => ∃ i ∈ e.bitIndices, val w = 2 ^ i)
  have hmap : Tb.map ⟨val, hval⟩ = e.bitIndices.toFinset.image (2 ^ ·) := by
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_image,
      List.mem_toFinset, Tb]
    constructor
    · rintro ⟨w, ⟨i, hi, hw⟩, rfl⟩; exact ⟨i, hi, hw.symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨w, hw, -⟩ := hbits i hi
      exact ⟨w, ⟨i, hi, hw⟩, hw⟩
  have hTsum : ∑ w ∈ Tb, val w = e := by
    have h1 : ∑ w ∈ Tb, val w = ∑ z ∈ Tb.map ⟨val, hval⟩, z := by rw [sum_map]; rfl
    rw [h1, hmap, sum_image (fun p _ q _ h => Nat.pow_right_injective (le_refl 2) h),
      List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]
  have hyT : y ∉ Tb := by
    simp only [Tb, mem_filter, mem_univ, true_and, not_exists, not_and]
    exact fun i hi h => hy i hi h
  have hTne : Tb.Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro h; rw [h, sum_empty] at hTsum; omega
  intro hsf
  apply hsf x (insert y Tb)
  · intro w hw
    rw [SimpleGraph.sup_adj]
    rcases mem_insert.1 hw with rfl | hw
    · right; rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy'⟩
    · left
      obtain ⟨i, hi, hwi⟩ := (mem_filter.1 hw).2
      obtain ⟨w', hw', hadj⟩ := hbits i hi
      rwa [hval (hwi.trans hw'.symm)]
  · rw [card_insert_of_notMem hyT]
    have := hTne.card_pos; omega
  · rw [sum_insert hyT, hTsum]; omega

lemma bits_lt {e i : ℕ} (hi : i ∈ e.bitIndices) : 2 ^ i ≤ e := Nat.two_pow_le_of_mem_bitIndices hi

lemma bits_pos_of_even {e i : ℕ} (he : Even e) (hi : i ∈ e.bitIndices) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [Nat.mem_bitIndices, Nat.testBit_zero] at hi
    obtain ⟨r, rfl⟩ := he
    simp at hi; omega
  · exact h

lemma consG_saturated (k m : ℕ) (hm : m < 2 ^ k) : Saturated (consG k m) Subtype.val := by
  intro u v huv hnadj
  have hval : Function.Injective (Subtype.val : {x // x ∈ Sset k m} → ℕ) := Subtype.val_injective
  have hvne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  -- a vertex `2^i` with `i ≤ k` exists
  have hvert : ∀ i ≤ k, 2 ^ i ∈ Sset k m := fun i hi => mem_Sset.2 (Or.inl ⟨i, hi, rfl⟩)
  -- generic: odd `x ≥ 3` and `y < x` with `x - y` even: witness at `x`
  have oddcase : ∀ x y : {x // x ∈ Sset k m}, x ≠ y → Odd x.1 → 3 ≤ x.1 → y.1 < x.1 →
      Even (x.1 - y.1) → (¬ IsP y.1 ∨ y.1 = 1) →
      ¬ SumFree (consG k m ⊔ SimpleGraph.edge x y) Subtype.val := by
    intro x y hxy hxo hx3 hlt hev hy
    have hsub : y.1 + (x.1 - y.1) = x.1 := Nat.add_sub_cancel' hlt.le
    have hxbound : x.1 < 2 ^ (k + 1) := by
      rcases mem_Sset.1 x.2 with ⟨a, -, ha⟩ | ⟨i, -, him, hi⟩
      · exfalso; have := (show IsP x.1 from ⟨a, ha⟩).eq_one_of_odd hxo; omega
      · rw [pow_succ]; omega
    apply not_sumFree_of_bits _ _ hval x y hlt
    · intro i hi
      have h2i := bits_lt hi
      have hi1 := bits_pos_of_even hev hi
      have hik : i ≤ k := by
        have : 2 ^ i < 2 ^ (k + 1) := by
          have : 2 ^ i ≤ x.1 - y.1 := h2i
          omega
        exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this)
      refine ⟨⟨2 ^ i, hvert i hik⟩, rfl, ?_⟩
      show adjN x.1 (2 ^ i)
      have h2 : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
      have hlt2 : 2 ^ i < x.1 := by
        have : 2 ^ i ≤ x.1 - y.1 := h2i
        have := pos_of_mem_Sset y.2
        omega
      exact ⟨Nat.ne_of_gt hlt2, Or.inr (Or.inl ⟨hxo, hx3, ⟨i, rfl⟩, h2, hlt2⟩)⟩
    · intro i hi heq
      have hi1 := bits_pos_of_even hev hi
      rcases hy with hy | hy
      · exact hy ⟨i, heq⟩
      · have : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
        omega
    · exact hxy
  -- generic: power `p = 2^a`, odd `x ≥ 3` with `x < p`: witness at `p`
  have powcase : ∀ p x : {x // x ∈ Sset k m}, p ≠ x → IsP p.1 → Odd x.1 → 3 ≤ x.1 →
      x.1 < p.1 → ¬ SumFree (consG k m ⊔ SimpleGraph.edge p x) Subtype.val := by
    intro p x hpx hp hxo hx3 hlt
    have hsub : x.1 + (p.1 - x.1) = p.1 := Nat.add_sub_cancel' hlt.le
    obtain ⟨a, ha⟩ := hp
    have hak : a ≤ k := by
      rcases mem_Sset.1 p.2 with ⟨b, hb, hb'⟩ | ⟨i, -, -, hi⟩
      · rw [ha] at hb'; rw [Nat.pow_right_injective (le_refl 2) hb']; exact hb
      · exfalso
        have : Odd p.1 := ⟨i, hi⟩
        have := (show IsP p.1 from ⟨a, ha⟩).eq_one_of_odd this; omega
    apply not_sumFree_of_bits _ _ hval p x hlt
    · intro i hi
      have h2i := bits_lt hi
      have hia : i < a := by
        have : 2 ^ i < 2 ^ a := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      refine ⟨⟨2 ^ i, hvert i (by omega)⟩, rfl, ?_⟩
      show adjN p.1 (2 ^ i)
      refine ⟨?_, Or.inl ⟨⟨a, ha⟩, ⟨i, rfl⟩⟩⟩
      rw [ha]; intro h; have := Nat.pow_right_injective (le_refl 2) h; omega
    · intro i hi heq
      have := (show IsP x.1 from ⟨i, heq⟩).eq_one_of_odd hxo; omega
    · exact hpx
  -- case analysis on the kinds of `u` and `v`
  have kind : ∀ z : {x // x ∈ Sset k m}, IsP z.1 ∨ (Odd z.1 ∧ 3 ≤ z.1) := by
    intro z
    rcases mem_Sset.1 z.2 with ⟨a, -, ha⟩ | ⟨i, hi, -, hz⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨⟨i, hz⟩, by omega⟩
  have hnadj' : ¬ adjN u.1 v.1 := hnadj
  rw [show SimpleGraph.edge u v = SimpleGraph.edge u v from rfl]
  rcases kind u with hu | ⟨huo, hu3⟩ <;> rcases kind v with hv | ⟨hvo, hv3⟩
  · exact absurd ⟨hvne, Or.inl ⟨hu, hv⟩⟩ hnadj'
  · -- u power, v odd
    rcases Nat.lt_or_ge v.1 u.1 with h | h
    · exact powcase u v huv hu hvo hv3 h
    · -- u < v; since not adjacent, u = 1
      have hu1 : u.1 = 1 := by
        by_contra h1
        have h2 : 2 ≤ u.1 := hu.two_le h1
        exact hnadj' ⟨hvne, Or.inr (Or.inr ⟨hvo, hv3, hu, h2, by omega⟩)⟩
      rw [SimpleGraph.edge_comm]
      apply oddcase v u huv.symm hvo hv3 (by omega)
      · rw [hu1]; obtain ⟨r, hr⟩ := hvo; exact ⟨r, by omega⟩
      · exact Or.inr hu1
  · -- u odd, v power
    rcases Nat.lt_or_ge u.1 v.1 with h | h
    · rw [SimpleGraph.edge_comm]; exact powcase v u huv.symm hv huo hu3 h
    · have hv1 : v.1 = 1 := by
        by_contra h1
        have h2 : 2 ≤ v.1 := hv.two_le h1
        exact hnadj' ⟨hvne, Or.inr (Or.inl ⟨huo, hu3, hv, h2, by omega⟩)⟩
      apply oddcase u v huv huo hu3 (by omega)
      · rw [hv1]; obtain ⟨r, hr⟩ := huo; exact ⟨r, by omega⟩
      · exact Or.inr hv1
  · -- both odd
    rcases Nat.lt_or_gt_of_ne hvne with h | h
    · rw [SimpleGraph.edge_comm]
      apply oddcase v u huv.symm hvo hv3 h
      · obtain ⟨r, hr⟩ := huo; obtain ⟨s, hs⟩ := hvo; exact ⟨s - r, by omega⟩
      · left; intro hp; have := hp.eq_one_of_odd huo; omega
    · apply oddcase u v huv huo hu3 h
      · obtain ⟨r, hr⟩ := huo; obtain ⟨s, hs⟩ := hvo; exact ⟨r - s, by omega⟩
      · left; intro hp; have := hp.eq_one_of_odd hvo; omega

lemma isP_mem_Sset {k m x : ℕ} (hx : x ∈ Sset k m) (hp : IsP x) : ∃ i ≤ k, x = 2 ^ i := by
  rcases mem_Sset.1 hx with h | ⟨i, hi, -, rfl⟩
  · exact h
  · exfalso; have := hp.eq_one_of_odd ⟨i, rfl⟩; omega

lemma card_Sset (k m : ℕ) : (Sset k m).card = k + 1 + m := by
  rw [Sset, card_union_of_disjoint, card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)),
    card_image_of_injective _ (fun a b h => by have : 2 * a + 1 = 2 * b + 1 := h; omega), card_range,
    Nat.card_Icc]
  · omega
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, hj'⟩ := mem_image.1 hx'
    have hp : IsP (2 ^ i) := ⟨i, rfl⟩
    have := hp.eq_one_of_odd ⟨j, hj'.symm⟩
    simp only [mem_Icc] at hj; omega

theorem consG_edges (k m : ℕ) [DecidableRel (consG k m).Adj] :
    (consG k m).edgeFinset.card ≤ (k + 1) * (Sset k m).card := by
  let _ : DecidablePred (fun w : {x // x ∈ Sset k m} => IsP w.1) := Classical.decPred _
  set Q := (univ : Finset {x // x ∈ Sset k m}).filter (fun w => IsP w.1)
  have hQ : Q.card ≤ k + 1 := by
    have : Q.map (Function.Embedding.subtype _) ⊆ (range (k + 1)).image (2 ^ ·) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      obtain ⟨i, hi, he⟩ := isP_mem_Sset w.2 (mem_filter.1 hw).2
      exact mem_image.2 ⟨i, mem_range.2 (by omega), he.symm⟩
    have := card_le_card this
    rw [card_map] at this
    exact this.trans (card_image_le.trans (by simp))
  have hsub : (consG k m).edgeFinset ⊆ Q.biUnion (fun q => (consG k m).incidenceFinset q) := by
    intro e he
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    · have hab : (consG k m).Adj a b := by simpa using he
      have hc : IsP a.1 ∨ IsP b.1 := by
        rcases hab.2 with ⟨ha, -⟩ | ⟨-, -, hb, -⟩ | ⟨-, -, ha, -⟩
        · exact Or.inl ha
        · exact Or.inr hb
        · exact Or.inl ha
      rw [mem_biUnion]
      rcases hc with ha | hb
      · exact ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩, by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_left_iff]; exact hab⟩
      · exact ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩, by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_right_iff]; exact hab⟩
  calc (consG k m).edgeFinset.card ≤ (Q.biUnion (fun q => (consG k m).incidenceFinset q)).card := card_le_card hsub
    _ ≤ ∑ q ∈ Q, ((consG k m).incidenceFinset q).card := card_biUnion_le
    _ = ∑ q ∈ Q, (consG k m).degree q := by simp [SimpleGraph.card_incidenceFinset_eq_degree]
    _ ≤ ∑ _q ∈ Q, (Sset k m).card := by
        apply sum_le_sum; intro q _
        have := (consG k m).degree_lt_card_verts q
        rw [Fintype.card_coe] at this; omega
    _ = Q.card * (Sset k m).card := by rw [sum_const, smul_eq_mul]
    _ ≤ (k + 1) * (Sset k m).card := Nat.mul_le_mul_right _ hQ

lemma log_add_two_le {n : ℕ} (hn : 4 ≤ n) : Nat.log 2 n + 2 ≤ n := by
  have hL : 2 ≤ Nat.log 2 n := by
    exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : ∀ L, 2 ≤ L → L + 2 ≤ 2 ^ L := by
    intro L hL
    induction L with
    | zero => omega
    | succ L ih =>
      rcases Nat.lt_or_ge L 2 with h | h
      · interval_cases L <;> simp_all
      · have := ih h; rw [pow_succ]; omega
  have := h2 _ hL
  omega

/-- **Upper bound.** For every `n ≥ 4` there is a sum-free edge-saturated labelled graph on
`n` vertices with at most `(⌊log₂ n⌋ + 2) n` edges. Hence `A399668(n) = O(n log n)`. -/
theorem upper_bound (n : ℕ) (hn : 4 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (_ : DecidableRel H.Adj) (g : W → ℕ),
      Fintype.card W = n ∧ SumFree H g ∧ Saturated H g ∧ (∀ v, 0 < g v) ∧
      H.edgeFinset.card ≤ (Nat.log 2 n + 2) * n := by
  classical
  set k := Nat.log 2 n + 1
  set m := n - 1 - k
  have hkn := log_add_two_le hn
  have hcard : (Sset k m).card = n := by rw [card_Sset]; omega
  have hm : m < 2 ^ k := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    have h2k : 2 ^ k = 2 ^ (Nat.log 2 n).succ := rfl
    omega
  refine ⟨{x // x ∈ Sset k m}, inferInstance, inferInstance, consG k m, inferInstance,
    Subtype.val, ?_, consG_sumFree k m, consG_saturated k m hm,
    fun v => pos_of_mem_Sset v.2, ?_⟩
  · rw [Fintype.card_coe, hcard]
  · have := consG_edges k m
    rw [hcard] at this
    convert this using 1

end A399668
