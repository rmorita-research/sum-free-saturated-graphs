module

public import Mathlib
public import A399668.Lower

public section

/-!
# OEIS A399668: the exact lower bound

The formula and the overall strategy (count vertices of small back-degree) are due to
J. Sponaugle (`jeffsponaugle/Mathpub` on GitHub, directory `A39966E`). The proof of `card_repeated_labels_le`
below is a shorter variant of the counting step for repeated labels.
-/

namespace A399668
open Finset

/-- `level r` is the least `c` with `r + 1 ≤ 2 ^ (c + 1) + c`: the back-degree forced on the
`r`-th vertex (`r ≥ 1`). -/
@[expose] noncomputable def level (r : ℕ) : ℕ := sInf {c | r + 1 ≤ 2 ^ (c + 1) + c}

lemma level_le_iff {r c : ℕ} : level r ≤ c ↔ r + 1 ≤ 2 ^ (c + 1) + c := by
  have hne : {c | r + 1 ≤ 2 ^ (c + 1) + c}.Nonempty :=
    ⟨r, by have := Nat.lt_two_pow_self (n := r + 1); simp only [Set.mem_ofPred_eq]; omega⟩
  constructor
  · intro h
    have h1 : r + 1 ≤ 2 ^ (level r + 1) + level r := Nat.sInf_mem hne
    have h2 : 2 ^ (level r + 1) ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro h; exact Nat.sInf_le h

/-- Layer-cake formula for a finite sum of naturals. -/
lemma sum_eq_layers {ι : Type*} (s : Finset ι) (g : ι → ℕ) (C : ℕ) (h : ∀ x ∈ s, g x ≤ C) :
    ∑ x ∈ s, g x = ∑ c ∈ range C, (s.filter (fun x => c < g x)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← card_filter]
  have : (range C).filter (fun c => c < g x) = range (g x) := by
    ext c; simp only [mem_filter, mem_range]; have := h x hx; omega
  rw [this, card_range]

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}

/-- Few labels occur on vertices with at most `t` lower neighbours. -/
lemma card_labels_le [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) (t : ℕ) (A : Finset V)
    (hA : ∀ u ∈ A, (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card ≤ t) :
    (A.image f).card ≤ 2 ^ t + t := by
  apply card_le_of_few_smaller
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  have h1 := card_smaller_labels_le hsf hsat hpos u
  simp only at h1
  have h2 := hA u hu
  have h3 := Nat.pow_le_pow_right (n := 2) (by norm_num) h2
  have h4 : ((A.image f).filter (· < f u)).card ≤
      ((univ.filter (fun w => f w < f u)).image f).card := by
    apply card_le_card
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨w, -, rfl⟩ := mem_image.1 hy1
    exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, hy2⟩, rfl⟩
  omega

/-- At most `2 ^ t` labels occur at least twice and are carried by a vertex with at most `t`
lower neighbours. -/
lemma card_repeated_labels_le [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) (t : ℕ) (A : Finset V)
    (hA : ∀ u ∈ A, (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card ≤ t)
    (hrep : ∀ u ∈ A, ∃ v, v ≠ u ∧ f v = f u) :
    (A.image f).card ≤ 2 ^ t := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨u, huA, humax⟩ := exists_max_image A f hne
  set D := univ.filter (fun w => G.Adj u w ∧ f w < f u) with hD
  -- labels occurring at least twice on `D`, with two chosen vertices each
  set K := (D.image f).filter (fun ℓ => ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ f a = ℓ ∧ f b = ℓ) with hK
  have hKe : ∀ ℓ : ℕ, ∃ p : V × V, ℓ ∈ K →
      p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ≠ p.2 ∧ f p.1 = ℓ ∧ f p.2 = ℓ := by
    intro ℓ
    by_cases h : ℓ ∈ K
    · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := (mem_filter.1 h).2
      exact ⟨(a, b), fun _ => ⟨ha, hb, h1, h2, h3⟩⟩
    · exact ⟨(u, u), fun h' => absurd h' h⟩
  choose p hp using hKe
  -- the singletons of the second chosen vertices give no new subset sums
  set B : Finset (Finset V) := K.image (fun ℓ => {(p ℓ).2}) with hB
  have hBcard : B.card = K.card := by
    apply card_image_of_injOn
    intro ℓ hℓ m hm h
    have h' : (p ℓ).2 = (p m).2 := by simpa using h
    rw [← (hp ℓ hℓ).2.2.2.2, ← (hp m hm).2.2.2.2, h']
  have hBsub : B ⊆ D.powerset := by
    intro S hS
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hS
    exact mem_powerset.2 (singleton_subset_iff.2 (hp ℓ hℓ).2.1)
  have hcov : A.image f ⊆ K ∪ (D.powerset \ B).image (fun S => f u - ∑ w ∈ S, f w) := by
    intro ℓ hℓ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hℓ
    rcases Nat.lt_or_ge (f a) (f u) with hlt | hge
    · by_cases hall : ∀ v, f v = f a → v ∈ D
      · obtain ⟨b, hba, hfb⟩ := hrep a ha
        refine mem_union_left _ (mem_filter.2 ⟨mem_image_of_mem f (hall a rfl), ?_⟩)
        exact ⟨b, hall b hfb, a, hall a rfl, hba, hfb, rfl⟩
      · push Not at hall
        obtain ⟨v, hv, hvD⟩ := hall
        have hvlt : f v < f u := by omega
        have huv : u ≠ v := by rintro rfl; omega
        have hnadj : ¬ G.Adj u v := fun h => hvD (mem_filter.2 ⟨mem_univ _, h, hvlt⟩)
        obtain ⟨S, -, hS, hsum⟩ := diff_subset_sum hsf hsat hpos huv hnadj hvlt
        have hSD : S ⊆ D := fun w hw => mem_filter.2 ⟨mem_univ _, hS w hw⟩
        refine mem_union_right _ (mem_image.2 ?_)
        by_cases hSB : S ∈ B
        · obtain ⟨m, hm, rfl⟩ := mem_image.1 hSB
          obtain ⟨h1, h2, h3, h4, h5⟩ := hp m hm
          refine ⟨{(p m).1}, mem_sdiff.2 ⟨mem_powerset.2 (singleton_subset_iff.2 h1), ?_⟩, ?_⟩
          · intro h
            obtain ⟨m', hm', h'⟩ := mem_image.1 h
            have h' : (p m').2 = (p m).1 := by simpa using h'
            have : m' = m := by rw [← (hp m' hm').2.2.2.2, ← h4, h']
            subst this; exact h3 h'.symm
          · rw [sum_singleton] at hsum ⊢; omega
        · exact ⟨S, mem_sdiff.2 ⟨mem_powerset.2 hSD, hSB⟩, by omega⟩
    · have : f a = f u := le_antisymm (humax a ha) hge
      refine mem_union_right _ (mem_image.2 ⟨∅, mem_sdiff.2 ⟨empty_mem_powerset _, ?_⟩, by simp [this]⟩)
      intro h
      obtain ⟨m, -, h'⟩ := mem_image.1 h
      exact (singleton_nonempty _).ne_empty h'
  have h1 := card_le_card hcov
  have h2 := card_union_le K ((D.powerset \ B).image (fun S => f u - ∑ w ∈ S, f w))
  have h3 : ((D.powerset \ B).image (fun S => f u - ∑ w ∈ S, f w)).card ≤ (D.powerset \ B).card :=
    card_image_le
  have h4 : (D.powerset \ B).card + B.card = 2 ^ D.card := by
    rw [card_sdiff_add_card_eq_card hBsub, card_powerset]
  have h5 : 2 ^ D.card ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (hA u huA)
  omega

/-- Neighbours of `u` that come earlier in the order by label, ties broken by `idx`. -/
@[expose] def back [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f idx : V → ℕ) (u : V) :
    Finset V :=
  univ.filter (fun w => G.Adj u w ∧ (f w < f u ∨ (f w = f u ∧ idx w < idx u)))

/-- Every edge is counted once, at its later endpoint. -/
lemma sum_back [Fintype V] [DecidableRel G.Adj] (idx : V → ℕ) (hidx : Function.Injective idx) :
    ∑ u, (back G f idx u).card = G.edgeFinset.card := by
  have h1 : ∀ u, G.degree u = (back G f idx u).card +
      (univ.filter (fun w => G.Adj w u ∧ (f u < f w ∨ (f u = f w ∧ idx u < idx w)))).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, back, ← card_union_of_disjoint]
    · congr 1; ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        have hne : idx w ≠ idx u := fun e => h.ne (hidx e).symm
        have h' := h.symm
        rcases Nat.lt_trichotomy (f w) (f u) with h2 | h2 | h2
        · exact Or.inl ⟨h, Or.inl h2⟩
        · rcases Nat.lt_or_gt_of_ne hne with h3 | h3
          · exact Or.inl ⟨h, Or.inr ⟨h2, h3⟩⟩
          · exact Or.inr ⟨h', Or.inr ⟨h2.symm, h3⟩⟩
        · exact Or.inr ⟨h', Or.inl h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact h.symm
    · rw [disjoint_filter]; rintro w - ⟨-, h2⟩ ⟨-, h3⟩; omega
  have h2 : ∑ u, (back G f idx u).card = ∑ u,
      (univ.filter (fun w => G.Adj w u ∧ (f u < f w ∨ (f u = f w ∧ idx u < idx w)))).card := by
    simp_rw [back, card_filter]
    exact sum_comm
  have h3 := G.sum_degrees_eq_twice_card_edges
  simp_rw [h1] at h3
  rw [sum_add_distrib, ← h2] at h3
  omega

/-- At most `2 ^ (c + 1) + c - 1` vertices have back-degree at most `c`. -/
lemma card_back_le [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v)
    (idx : V → ℕ) (hidx : Function.Injective idx) (c : ℕ) :
    (univ.filter (fun u => (back G f idx u).card ≤ c)).card + 1 ≤ 2 ^ (c + 1) + c := by
  classical
  let e : V → ℕ := fun u => (univ.filter (fun w => f w = f u ∧ idx w < idx u)).card
  let d : V → ℕ := fun u => (univ.filter (fun w => G.Adj u w ∧ f w < f u)).card
  have hb : ∀ u, (back G f idx u).card = d u + e u := by
    intro u
    simp only [d, e, back]
    rw [← card_union_of_disjoint]
    · congr 1; ext w
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, h2 | h2⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr h2
      · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
        · exact ⟨h, Or.inl h2⟩
        · refine ⟨adj_of_eq hsf hsat hpos ?_ h.symm, Or.inr ⟨h, h2⟩⟩
          rintro rfl; omega
    · rw [disjoint_filter]; rintro w - ⟨-, h2⟩ ⟨h3, -⟩; omega
  -- within one label class, `e` is injective
  have he : ∀ u v, f u = f v → e u = e v → u = v := by
    have key : ∀ u v, f u = f v → idx u < idx v → e u < e v := by
      intro u v h hlt
      apply card_lt_card
      refine ⟨fun w hw => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hw ⊢; omega
      · have := hsub (mem_filter.2 ⟨mem_univ u, h, hlt⟩)
        simp at this
    intro u v h h'
    rcases Nat.lt_trichotomy (idx u) (idx v) with h1 | h1 | h1
    · have := key u v h h1; omega
    · exact hidx h1
    · have := key v u h.symm h1; omega
  set Q := univ.filter (fun u => (back G f idx u).card ≤ c) with hQ
  have hQe : ∀ u ∈ Q, d u + e u ≤ c := fun u hu => by rw [← hb]; exact (mem_filter.1 hu).2
  have hcard : ∀ i, (Q.filter (fun u => e u = i)).card = ((Q.filter (fun u => e u = i)).image f).card := by
    intro i
    refine (card_image_of_injOn ?_).symm
    intro u hu v hv h
    exact he u v h ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
  have h0 : (Q.filter (fun u => e u = 0)).card ≤ 2 ^ c + c := by
    rw [hcard]
    refine card_labels_le hsf hsat hpos c _ fun u hu => ?_
    have := hQe u (mem_filter.1 hu).1
    simp only [d] at this; omega
  have hi : ∀ i ∈ range c, (Q.filter (fun u => e u = i + 1)).card ≤ 2 ^ (c - 1 - i) := by
    intro i hi
    rw [hcard]
    refine card_repeated_labels_le hsf hsat hpos _ _ (fun u hu => ?_) (fun u hu => ?_)
    · have h1 := hQe u (mem_filter.1 hu).1
      have h2 := (mem_filter.1 hu).2
      simp only [d] at h1; omega
    · have h2 : 0 < e u := by have := (mem_filter.1 hu).2; omega
      obtain ⟨v, hv⟩ := card_pos.1 h2
      have hv := (mem_filter.1 hv).2
      exact ⟨v, by rintro rfl; omega, hv.1⟩
  have hsum : Q.card = ∑ i ∈ range (c + 1), (Q.filter (fun u => e u = i)).card := by
    refine card_eq_sum_card_fiberwise fun u hu => ?_
    have := hQe u hu
    simp only [coe_range, Set.mem_Iio]; omega
  rw [sum_range_succ'] at hsum
  have h2 := sum_le_sum hi
  rw [sum_range_reflect (fun j => 2 ^ j) c] at h2
  have h3 : ∑ j ∈ range c, 2 ^ j + 1 = 2 ^ c := by
    have := Nat.geomSum_eq (le_refl 2) c
    have h4 := Nat.one_le_two_pow (n := c)
    simp at this; omega
  rw [pow_succ]
  omega

/-- **Exact lower bound.** -/
theorem exact_lower [Fintype V] [DecidableRel G.Adj]
    (hsf : SumFree G f) (hsat : Saturated G f) (hpos : ∀ v, 0 < f v) :
    ∑ r ∈ Icc 1 (Fintype.card V), level r ≤ G.edgeFinset.card := by
  classical
  let eqv := Fintype.equivFin V
  let idx : V → ℕ := fun v => (eqv v : ℕ)
  have hidx : Function.Injective idx := fun a b h => eqv.injective (Fin.ext h)
  rw [← sum_back (f := f) idx hidx]
  set n := Fintype.card V with hn
  set C := ∑ r ∈ Icc 1 n, level r + ∑ u, (back G f idx u).card with hC
  rw [sum_eq_layers (Icc 1 n) level C, sum_eq_layers univ (fun u => (back G f idx u).card) C]
  · refine sum_le_sum fun c _ => ?_
    have h1 := card_back_le hsf hsat hpos idx hidx c
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun u => (back G f idx u).card ≤ c)
    simp only [not_le] at h2
    rw [card_univ, ← hn] at h2
    have h3 : (Icc 1 n).filter (fun r => c < level r) ⊆ Icc (2 ^ (c + 1) + c) n := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      have := mt level_le_iff.2 (not_le.2 hr2)
      have := (mem_Icc.1 hr1).2
      exact mem_Icc.2 ⟨by omega, this⟩
    have h4 := card_le_card h3
    rw [Nat.card_Icc] at h4
    omega
  · intro u _
    have := single_le_sum (f := fun u => (back G f idx u).card) (fun _ _ => Nat.zero_le _) (mem_univ u)
    exact this.trans (Nat.le_add_left _ _)
  · intro r hr
    have := single_le_sum (f := level) (fun _ _ => Nat.zero_le _) hr
    omega

end A399668
