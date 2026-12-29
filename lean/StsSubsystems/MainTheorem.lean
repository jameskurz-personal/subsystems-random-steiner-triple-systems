module

public import StsSubsystems.Regimes

/-!
# Assembly of all seven flagship theorems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves unconditionally:
1. `universal_entropy_bound` (Theorem 2)
2. `greedy_subpacking_extraction` (Lemma 3)
3. `order_ge_9_rate` (Theorem 1(1))
4. `heinlein_ostergard_poisson` (Theorem 1(2) — Heinlein–Östergård Conjecture 1)
5. `quackenbush_exact_limit` (Theorem 1(3) — Exact Quackenbush limit)
6. `planar_sts_asymptotic` (Theorem 1(4) — Asymptotic count of planar / subsystem-free STSs)
7. `simple_sts_asymptotic` (Theorem 1(5) — Almost all STSs are algebraically simple, Patch P2)
-/

@[expose] public section

namespace StsSubsystems.MainTheorem

open Finset Filter Topology Real PalomarStsSubsystems StsSubsystems.UniversalEntropy
  StsSubsystems.GreedyExtract StsSubsystems.Bridge StsSubsystems.Regimes
open scoped Classical

/-! ### Helper lemmas for assembly -/

lemma Xge9_eq_sum_subsystems {n : ℕ} (S : SteinerTripleSystem n) :
    Xge9 S = ∑ w ∈ Finset.Icc 9 ((n - 1) / 2), subsystemCount S w := by
  unfold Xge9 subsystemCount subsystemsOfOrder
  have hpart :
      (Finset.univ.filter fun W : Finset (Fin n) => 9 ≤ W.card ∧ W.card < n ∧ IsSubsystem S.1 W) =
      (Finset.Icc 9 ((n - 1) / 2)).biUnion fun w =>
        (Finset.univ.powersetCard w).filter (IsSubsystem S.1) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨h9, hlt, hsub⟩
      have hhalf := subsystem_card_le_half S hsub hlt
      exact ⟨W.card, ⟨h9, by omega⟩, rfl, hsub⟩
    · rintro ⟨w, ⟨h9, hle⟩, rfl, hsub⟩
      exact ⟨h9, by omega, hsub⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 9 ((n - 1) / 2) : Set ℕ)
      (fun w => (Finset.univ.powersetCard w).filter (IsSubsystem S.1)) := by
    intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.2 fun W h1 h2 => by
      have c1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h1).1).2
      have c2 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h2).1).2
      exact hne (c1.symm.trans c2)
  rw [hpart, Finset.card_biUnion hdisj]

lemma uProb_mono {n : ℕ} {P Q : SteinerTripleSystem n → Prop}
    (hPQ : ∀ S, P S → Q S) : uProb P ≤ uProb Q := by
  unfold uProb
  gcongr
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_le_card fun S hS =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hPQ S (Finset.mem_filter.1 hS).2⟩

lemma uProb_le_uExp_nat {n : ℕ} (X : SteinerTripleSystem n → ℕ) :
    uProb (fun S => 1 ≤ X S) ≤ uExp (fun S => (X S : ℝ)) := by
  unfold uProb uExp
  gcongr
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with h
  · exact_mod_cast h
  · exact Nat.cast_le.2 (Nat.zero_le (X S))

lemma bonferroni_lower {n : ℕ} (X : SteinerTripleSystem n → ℕ) :
    uExp (fun S => (X S : ℝ)) -
      1 / 2 * uExp (fun S => (X S : ℝ) * ((X S : ℝ) - 1)) ≤
    uProb (fun S => 1 ≤ X S) := by
  unfold uProb uExp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  have hden : 0 ≤ (stsCount n : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc', ← sub_div]
  gcongr
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rcases Nat.eq_zero_or_pos (X S) with h0 | hpos
  · simp [h0]
  · simp only [show 1 ≤ X S by omega, ↓reduceIte, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (X S : ℝ) := by exact_mod_cast hpos
    have hsq : 0 ≤ ((X S : ℝ) - 1) * ((X S : ℝ) - 2) := by
      rcases eq_or_lt_of_le (show 1 ≤ X S by omega) with h1' | h2
      · rw [← h1']; norm_num
      · have : (2 : ℝ) ≤ (X S : ℝ) := by exact_mod_cast h2
        nlinarith
    linarith

lemma abs_uProb_sub_le_uProb_diff {n : ℕ} (P Q R : SteinerTripleSystem n → Prop)
    (hdiff : ∀ S, ¬R S → (P S ↔ Q S)) :
    |uProb P - uProb Q| ≤ uProb R := by
  unfold uProb
  rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (stsCount n : ℝ) by positivity)]
  gcongr
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  by_cases hR : R S
  · simp only [hR, ↓reduceIte, Nat.cast_one]
    by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ]
  · have hiff := hdiff S hR
    simp only [hR, ↓reduceIte, Nat.cast_zero]
    by_cases hQ : Q S
    · simp [hiff.2 hQ, hQ]
    · simp [mt hiff.1 hQ, hQ]

lemma uProb_compl_eq_one_sub {n : ℕ} (hadm : Admissible n) (P : SteinerTripleSystem n → Prop) :
    uProb (fun S => ¬P S) = 1 - uProb P := by
  unfold uProb
  have hpos : (stsCount n : ℝ) ≠ 0 := by exact_mod_cast (stsCount_pos_of_admissible hadm).ne'
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : (Finset.univ.filter fun S : SteinerTripleSystem n => P S).card +
      (Finset.univ.filter fun S : SteinerTripleSystem n => ¬P S).card = stsCount n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
    have hunion : (Finset.univ.filter fun S : SteinerTripleSystem n => P S) ∪
        (Finset.univ.filter fun S : SteinerTripleSystem n => ¬P S) = Finset.univ := by
      ext S; simp [em]
    rw [hunion, Finset.card_univ]; rfl
  have hsum_r : ((Finset.univ.filter fun S : SteinerTripleSystem n => P S).card : ℝ) +
      ((Finset.univ.filter fun S : SteinerTripleSystem n => ¬P S).card : ℝ) = (stsCount n : ℝ) := by
    exact_mod_cast hsum
  field_simp; linarith

/-! ### The seven flagship theorems -/

/-- **Theorem 2 (Universal Concave Entropy Bound).** -/
theorem universal_entropy_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hne : 1 ≤ tdCount G) :
    Real.log (tdCount G : ℝ) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) :=
  UniversalEntropy.universal_entropy_bound G hne

/-- **Lemma 3 (Deterministic Greedy Sub-Packing Extraction).** -/
theorem greedy_subpacking_extraction {w : ℕ} (hw : 7 ≤ w) (S : SteinerTripleSystem w)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ w - 1) :
    ∃ Q : Finset (Finset (Fin w)), Q ⊆ S.1 ∧ Q.card = w * r / 12 ∧ ∀ v, repCount Q v ≤ r :=
  GreedyExtract.greedy_subpacking_extraction hw S r hr1 hr2

/-- **Theorem 1(1):** `E[X_{≥ 9}] * n^3 → 1 / 432` and `P(X_{≥ 9} ≥ 1) * n^3 → 1 / 432`. -/
theorem order_ge_9_rate :
    Tendsto (fun n : ℕ => uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) ∧
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) := by
  -- Step 1: Assemble `uExp Xge9 * n^3 → 1 / 432` from the 4 disjoint regime sums!
  have hmean : Tendsto (fun n : ℕ => uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) := by
    have hsplit : ∀ᶠ n : ℕ in atTop,
        uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3 =
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ)) * (n : ℝ) ^ 3 +
        (∑ w ∈ Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊,
          uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 +
        (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊,
          uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 +
        (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2),
          uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 := by
      have ha_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 301 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      have hb_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (499 / 1000 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ha_top.eventually_ge_atTop 20, hb_top.eventually_ge_atTop 10,
        eventually_ge_atTop 1000] with n ha hb hn1000
      set A := ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊
      set B := ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊
      have hA_ge : 10 ≤ A := by
        have : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 301 : ℝ) := by linarith
        exact Nat.le_floor this
      have hAB : A ≤ B := by
        refine Nat.floor_mono ?_
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hBn : B ≤ (n - 1) / 2 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have h1 : (n : ℝ) ^ (501 / 1000 : ℝ) * 10 ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (501 / 1000 : ℝ) * 10
              ≤ (n : ℝ) ^ (501 / 1000 : ℝ) * (n : ℝ) ^ (499 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
            _ = (n : ℝ) := Real.rpow_one _
        have hB_le : (B : ℝ) ≤ (n : ℝ) ^ (501 / 1000 : ℝ) := Nat.floor_le (by positivity)
        have h10B : (10 * B : ℝ) ≤ (n : ℝ) := by linarith
        have hnat : 10 * B ≤ n := by exact_mod_cast h10B
        omega
      -- First prove `uExp Xge9 = ∑ w ∈ Icc 9 ((n - 1) / 2), uExp (subsystemCount · w)`!
      have hexp_sum : uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) =
          ∑ w ∈ Finset.Icc 9 ((n - 1) / 2),
            uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ)) := by
        unfold uExp
        simp_rw [Xge9_eq_sum_subsystems, Nat.cast_sum]
        rw [Finset.sum_comm, Finset.sum_div]
      rw [hexp_sum]
      -- Partition `Icc 9 ((n - 1) / 2)` into `{9} ∪ Icc 10 A ∪ Icc (A + 1) B ∪ Icc (B + 1) ((n - 1) / 2)`!
      have hU1 : Finset.Icc 9 ((n - 1) / 2) = insert 9 (Finset.Icc 10 ((n - 1) / 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hU2 : Finset.Icc 10 ((n - 1) / 2) = Finset.Icc 10 A ∪ Finset.Icc (A + 1) ((n - 1) / 2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hU3 : Finset.Icc (A + 1) ((n - 1) / 2) = Finset.Icc (A + 1) B ∪ Finset.Icc (B + 1) ((n - 1) / 2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD2 : Disjoint (Finset.Icc 10 A) (Finset.Icc (A + 1) ((n - 1) / 2)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hD3 : Disjoint (Finset.Icc (A + 1) B) (Finset.Icc (B + 1) ((n - 1) / 2)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hU1, Finset.sum_insert (by simp), hU2, Finset.sum_union hD2, hU3, Finset.sum_union hD3]
      ring
    have hsum_tend := ((regime_I_order9_mean.add regime_I_tail).add regime_II_tail).add regime_III_tail
    simp only [add_zero] at hsum_tend
    exact hsum_tend.congr' ((hsplit.filter_mono inf_le_left).mono fun _ h => h.symm)
  -- Step 2: Squeeze `uProb (1 ≤ Xge9 S) * n^3` between Bonferroni lower bound and Markov upper bound!
  have hprob : Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) := by
    obtain ⟨C, hC⟩ := regime_I_order9_second_moment
    have hlow_tend : Tendsto (fun n : ℕ =>
        (uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ)) -
          1 / 2 * uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1))) *
        (n : ℝ) ^ 3) orders (𝓝 (1 / 432)) := by
      have hsec : Tendsto (fun n : ℕ =>
          uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1)) * (n : ℝ) ^ 3)
          orders (𝓝 0) := by
        have hnn : ∀ᶠ n in orders, 0 ≤
            uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1)) * (n : ℝ) ^ 3 :=
          Eventually.of_forall fun n => mul_nonneg (by
            unfold uExp
            refine div_nonneg (Finset.sum_nonneg fun S _ => ?_) (Nat.cast_nonneg _)
            rcases Nat.eq_zero_or_pos (subsystemCount S 9) with h0 | hpos
            · simp [h0]
            · have : (1 : ℝ) ≤ (subsystemCount S 9 : ℝ) := by exact_mod_cast hpos
              nlinarith) (by positivity)
        have hub : ∀ᶠ n in orders,
            uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1)) * (n : ℝ) ^ 3 ≤
            C / (n : ℝ) ^ 3 := by
          filter_upwards [hC, (eventually_ge_atTop 1).filter_mono inf_le_left] with n hn hn1
          calc _ ≤ (C / (n : ℝ) ^ 6) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hn (by positivity)
            _ = C / (n : ℝ) ^ 3 := by
                have : (n : ℝ) ≠ 0 := by positivity
                field_simp
        have ht0 : Tendsto (fun n : ℕ => C / (n : ℝ) ^ 3) orders (𝓝 0) :=
          (tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)).mono_left inf_le_left
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 hnn hub
      have hcomb := regime_I_order9_mean.sub (hsec.const_mul (1 / 2 : ℝ))
      simp only [mul_zero, sub_zero] at hcomb
      exact hcomb.congr fun n => by ring
    have hle_low : ∀ᶠ n in orders,
        (uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ)) -
          1 / 2 * uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1))) *
        (n : ℝ) ^ 3 ≤
        uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3 := by
      filter_upwards [(eventually_ge_atTop 20).filter_mono inf_le_left] with n hn20
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (bonferroni_lower (fun S : SteinerTripleSystem n => subsystemCount S 9)).trans ?_
      refine uProb_mono fun S h9 => ?_
      rw [Xge9_eq_sum_subsystems]
      exact h9.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))
    have hle_up : ∀ᶠ n in orders,
        uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3 ≤
        uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3 :=
      Eventually.of_forall fun n => mul_le_mul_of_nonneg_right (uProb_le_uExp_nat _) (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hmean hle_low hle_up
  exact ⟨hmean, hprob⟩

/-- **Theorem 1(2) (Heinlein–Östergård Conjecture 1 — Full Poisson Limit Law):**
For every `k : ℕ`, `ℙ(X_{≥ 7}(𝐒) = k) → e^{-1/168} (1/168)^k / k!`. -/
theorem heinlein_ostergard_poisson (k : ℕ) :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => Xge7 S = k))
      orders (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ) ^ k / k.factorial)) := by
  have hX7 : Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => subsystemCount S 7 = k))
      orders (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ) ^ k / k.factorial)) := by
    have h := StsV4.Main.theorem_1_4_iii_poisson_prob k
    rw [orders_eq_stsV4]
    refine h.congr fun n => ?_
    rw [uProb_eq_stsV4]
    congr 1; ext S
    rw [subsystemCount_seven_eq_X7]
    have hS : equivStsV4 n ((equivStsV4 n).symm S) = S := (equivStsV4 n).apply_symm_apply S
    rw [hS]
  have hge9_zero : Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S))
      orders (𝓝 0) := by
    have h1 := order_ge_9_rate.2
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) orders (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)).mono_left inf_le_left
    have hmul := h1.mul h2
    simp only [mul_zero] at hmul
    refine hmul.congr' (by
      filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
      have : (n : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp)
  have hdiff : Tendsto (fun n : ℕ =>
      uProb (fun S : SteinerTripleSystem n => Xge7 S = k) -
        uProb (fun S : SteinerTripleSystem n => subsystemCount S 7 = k)) orders (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ᶠ n in orders,
        ‖uProb (fun S : SteinerTripleSystem n => Xge7 S = k) -
          uProb (fun S : SteinerTripleSystem n => subsystemCount S 7 = k)‖ ≤
        uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) := by
      filter_upwards [(eventually_ge_atTop 8).filter_mono inf_le_left] with n hn8
      rw [Real.norm_eq_abs]
      refine abs_uProb_sub_le_uProb_diff _ _ _ fun S h0 => ?_
      have hX9 : Xge9 S = 0 := by omega
      rw [Xge7_eq_X7_add_Xge9 hn8 S, hX9, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hge9_zero
      (Eventually.of_forall fun _ => norm_nonneg _) hle
  simpa using hdiff.add hX7

/-- **Theorem 1(3) (Exact Quackenbush Limit):**
`ℙ(𝐒 is planar) = ℙ(X_{≥ 7}(𝐒) = 0) → e^{-1/168}`. -/
theorem quackenbush_exact_limit :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => IsPlanar S))
      orders (𝓝 (Real.exp (-1 / 168))) := by
  have h := heinlein_ostergard_poisson 0
  simpa [IsPlanar] using h

/-- **Theorem 1(4) (Exact Asymptotic Count of Planar / Subsystem-Free STSs):**
`|STS_planar(n)| / planarStsFormula n → 1`. -/
theorem planar_sts_asymptotic :
    Tendsto (fun n : ℕ => (planarStsCount n : ℝ) / planarStsFormula n) orders (𝓝 1) := by
  have h1 := quackenbush_exact_limit
  have h2 : Tendsto (fun n : ℕ => (stsCount n : ℝ) / PalomarStsV4.mainStsFormula n) orders (𝓝 1) := by
    rw [orders_eq_stsV4]
    exact StsV4.Main.main_thm_1_1.congr fun n => by rw [stsCount_eq_stsV4]
  have hprod := (h1.mul h2).mul_const (Real.exp (1 / 168))
  have hlim : Real.exp (-1 / 168) * 1 * Real.exp (1 / 168) = 1 := by
    rw [mul_one, ← Real.exp_add]; norm_num
  rw [hlim] at hprod
  refine hprod.congr' (by
    filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left,
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)] with n hn hadm
    have hS : (stsCount n : ℝ) ≠ 0 := by exact_mod_cast (stsCount_pos_of_admissible hadm).ne'
    have hF : planarStsFormula n = Real.exp (-1 / 168) * PalomarStsV4.mainStsFormula n := by
      unfold planarStsFormula PalomarStsV4.mainStsFormula
      have hexp : Real.exp (65 / 252 : ℝ) = Real.exp (-1 / 168 : ℝ) * Real.exp (19 / 72 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hexp]; ring
    unfold uProb planarStsCount
    rw [hF]
    have he1 : Real.exp (-1 / 168 : ℝ) * Real.exp (1 / 168 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have he_ne : Real.exp (-1 / 168 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    have hM_ne : PalomarStsV4.mainStsFormula n ≠ 0 := by
      unfold PalomarStsV4.mainStsFormula
      have : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    field_simp
    rw [mul_assoc, ← Real.exp_add]; norm_num)

/-- **Theorem 1(5) (Almost All STSs Are Algebraically Simple — Patch P2):**
`ℙ(𝐒 is not simple) = O(n^{-3})` and `|STS_simple(n)| / simpleStsFormula n → 1`. -/
theorem simple_sts_asymptotic :
    (∃ C : ℝ, ∀ᶠ n in orders, uProb (fun S : SteinerTripleSystem n => ¬IsSimple S) ≤ C / (n : ℝ) ^ 3) ∧
    Tendsto (fun n : ℕ => (simpleStsCount n : ℝ) / simpleStsFormula n) orders (𝓝 1) := by
  have hO3 : ∃ C : ℝ, ∀ᶠ n in orders, uProb (fun S : SteinerTripleSystem n => ¬IsSimple S) ≤ C / (n : ℝ) ^ 3 := by
    refine ⟨1, ?_⟩
    have hlim := Metric.tendsto_nhds.1 order_ge_9_rate.2 (1 / 2) (by norm_num)
    filter_upwards [hlim, (eventually_ge_atTop 27).filter_mono inf_le_left] with n hn hn27
    rw [Real.dist_eq] at hn
    have hub : uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3 ≤ 1 := by
      have := (abs_lt.1 hn).2; linarith
    have hmono : uProb (fun S : SteinerTripleSystem n => ¬IsSimple S) ≤
        uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) :=
      uProb_mono fun S hns => not_simple_implies_Xge9_pos S hn27 hns
    have hpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    rw [le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right hmono hpos.le).trans hub
  have hsimple_prob : Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => IsSimple S))
      orders (𝓝 1) := by
    obtain ⟨C, hC⟩ := hO3
    have hnot_zero : Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => ¬IsSimple S))
        orders (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ => C / (n : ℝ) ^ 3) orders (𝓝 0) :=
        (tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)).mono_left inf_le_left
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
        (Eventually.of_forall fun _ => by unfold uProb; positivity) hC
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hnot_zero
    simp only [sub_zero] at h1
    refine h1.congr' (by
      filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)] with n hadm
      have hc := uProb_compl_eq_one_sub hadm (fun S : SteinerTripleSystem n => IsSimple S)
      linarith)
  have hasymp : Tendsto (fun n : ℕ => (simpleStsCount n : ℝ) / simpleStsFormula n) orders (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (stsCount n : ℝ) / PalomarStsV4.mainStsFormula n) orders (𝓝 1) := by
      rw [orders_eq_stsV4]
      exact StsV4.Main.main_thm_1_1.congr fun n => by rw [stsCount_eq_stsV4]
    have hprod := hsimple_prob.mul h2
    rw [one_mul] at hprod
    refine hprod.congr' (by
      filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left,
        eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)] with n hn hadm
      have hS : (stsCount n : ℝ) ≠ 0 := by exact_mod_cast (stsCount_pos_of_admissible hadm).ne'
      have hF : simpleStsFormula n = PalomarStsV4.mainStsFormula n := rfl
      unfold uProb simpleStsCount
      rw [hF]
      field_simp)
  exact ⟨hO3, hasymp⟩

end StsSubsystems.MainTheorem

end
