module

public import StsSubsystems.Bridge

/-!
# Three-regime analysis of proper subsystems of order `w ≥ 9`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves the four quantitative regime bounds:
1. `regime_I_order9`: `E[X_9] * n^3 → 1 / 432` and `E[X_9 (X_9 - 1)] = O(n^{-6})` (Bonferroni).
2. `regime_I_tail`: `∑_{10 ≤ w ≤ n^{1/301}} E[X_w] = o(n^{-3})`.
3. `regime_II_tail` (Patch P1): `∑_{n^{1/301} < w ≤ n^{501/1000}} E[X_w] = o(n^{-3})` via Lemma 3 + `TdHost.Main.cor_1_4_partial`.
4. `regime_III_tail`: `∑_{n^{501/1000} < w ≤ (n-1)/2} E[X_w] = o(n^{-3})` via Theorem 2 + `StsV4.Main.main_thm_1_1_log`.
-/

@[expose] public section

namespace StsSubsystems.Regimes

open Finset Filter Topology Real PalomarStsSubsystems StsSubsystems.DiscreteConcavity
  StsSubsystems.UniversalEntropy StsSubsystems.GreedyExtract StsSubsystems.OrderNine
  StsSubsystems.Bridge
open scoped Classical

/-! ### 0. Elementary asymptotic and combinatorial helpers -/

/-- `(m.choose k : ℝ) ≤ (Real.exp 1 * m / k) ^ k` for `1 ≤ k`. -/
lemma choose_le_exp_div_pow (m k : ℕ) (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by
    have hnat : m.choose k * k.factorial ≤ m ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (by positivity) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
    have hterm := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    exact hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchoose : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).2 h1
  calc (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := hchoose
    _ = ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]; field_simp
    _ ≤ ((m : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
        rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by
          rw [← Real.exp_natCast_mul, mul_one]]
        rw [mul_div_assoc, mul_pow, mul_comm]

/-- Trivial upper bound `(m.choose k : ℝ) ≤ (m : ℝ) ^ k`. -/
lemma choose_le_pow_real (m k : ℕ) : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by
  exact_mod_cast Nat.choose_le_pow m k

/-- For any `α > 0` and `C > 0`, `C * (log n)^2 ≤ n^α` eventually as `n → ∞`. -/
lemma eventually_log_sq_le_rpow {α C : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ α := by
  have h := isLittleO_log_rpow_atTop (show 0 < α / 2 by positivity)
  have hcomp : (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (α / 2)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (α / 2)) := EventuallyEq.rfl
  have htend : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (α / 2)) atTop (𝓝 0) :=
    (h.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ (α / 2)) ^ 2) atTop (𝓝 0) := by
    simpa using htend.pow 2
  have hev := (Metric.tendsto_nhds.1 hsq (1 / (max |C| 1)) (by positivity))
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), div_pow] at hn
  have hpow : ((n : ℝ) ^ (α / 2)) ^ 2 = (n : ℝ) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  rw [hpow, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos α)] at hn
  have hC_le : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  have h1 : (max |C| 1) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ α := by
    have hm := mul_le_mul_of_nonneg_left hn.le (by positivity : (0 : ℝ) ≤ max |C| 1)
    have hmul : max |C| 1 * (1 / max |C| 1 * (n : ℝ) ^ α) = (n : ℝ) ^ α := by
      have : max |C| 1 ≠ 0 := by positivity
      field_simp
    linarith
  nlinarith [sq_nonneg (Real.log (n : ℝ))]

/-- Uniform upper bound from `TdHost.Main.cor_1_4_partial` for `α = 1 / 301`:
eventually for all admissible `n` and all partial STSs `Q` with `repCount Q v ≤ (1/2) n^{1/301}`,
`uProb (Q ⊆ ·) ≤ 2 * (n ^ Q.card)⁻¹ * exp((1/n) ∑_v (repCount Q v)^2)`. -/
lemma uniform_partial_upper :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ Q : Finset (Finset (Fin n)),
      PalomarTdHost.IsPartialSTS Q →
      (∀ v, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ)) →
      uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) ≤
        2 * ((n : ℝ) ^ Q.card)⁻¹ * Real.exp (1 / (n : ℝ) * ∑ v : Fin n, (repCount Q v : ℝ) ^ 2) := by
  obtain ⟨ε, hε, hcor⟩ := TdHost.Main.cor_1_4_partial (1 / 301) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hε 1 zero_lt_one)
  refine ⟨max n₀ 1, fun n hn hadm Q hQ hrep => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hε1 : ε n ≤ 1 := by
    have := hn₀ n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hc := hcor n hadm Q hQ hrep
  have hpt_pos : 0 < PalomarTdHost.partialTerm Q := by
    unfold PalomarTdHost.partialTerm
    have : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  rw [uProb_contain_eq_tdHost]
  have hle1 : PalomarTdHost.containProb Q / PalomarTdHost.partialTerm Q ≤ 2 := by
    have := (abs_sub_le_iff.1 hc).1; linarith
  have hle2 : PalomarTdHost.containProb Q ≤ 2 * PalomarTdHost.partialTerm Q :=
    (div_le_iff₀ hpt_pos).1 hle1
  refine hle2.trans ?_
  unfold PalomarTdHost.partialTerm
  have hdrop :
      1 / (n : ℝ) * ∑ v : Fin n, (PalomarTdHost.repCount Q v : ℝ) ^ 2 -
        3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 - (PalomarTdHost.t3 (PalomarTdHost.coverGraph Q) : ℝ) / n ≤
      1 / (n : ℝ) * ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 := by
    have h1 : 0 ≤ 3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ (PalomarTdHost.t3 (PalomarTdHost.coverGraph Q) : ℝ) / (n : ℝ) := by positivity
    simp only [repCount_eq_tdHost]; linarith
  have hexp := Real.exp_le_exp.2 hdrop
  have hinv_nn : 0 ≤ ((n : ℝ) ^ Q.card)⁻¹ := by positivity
  calc 2 * (((n : ℝ) ^ Q.card)⁻¹ * Real.exp _)
      = 2 * ((n : ℝ) ^ Q.card)⁻¹ * Real.exp _ := by ring
    _ ≤ 2 * ((n : ℝ) ^ Q.card)⁻¹ * Real.exp (1 / (n : ℝ) * ∑ v : Fin n, (repCount Q v : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Every `STS(w)` embedded onto a `w`-subset `W ⊆ Fin n` is a `PalomarTdHost.IsPartialSTS`
with `w * (w - 1) / 6` blocks and repetition count `(w - 1) / 2` inside `W` (and `0` outside). -/
lemma embed_sts_partial {n w : ℕ} (W : Finset (Fin n)) (_hW : W.card = w)
    (eW : Fin w ≃ {x : Fin n // x ∈ W}) (Sw : SteinerTripleSystem w) :
    let Q := Sw.1.image (fun b => b.image fun i => (eW i).1)
    PalomarTdHost.IsPartialSTS Q ∧
    6 * Q.card = w * (w - 1) ∧
    (∀ v : Fin n, v ∈ W → 2 * repCount Q v = w - 1) ∧
    (∀ v : Fin n, v ∉ W → repCount Q v = 0) := by
  intro Q
  have hinj_e : Function.Injective (fun i : Fin w => (eW i).1) :=
    fun i j h => eW.injective (Subtype.ext h)
  have hQ_part : PalomarTdHost.IsPartialSTS Q := by
    refine ⟨fun b hb => ?_, fun b₁ hb₁ b₂ hb₂ hne u v hu₁ hu₂ hv₁ hv₂ => ?_⟩
    · rcases Finset.mem_image.1 hb with ⟨b₀, hb₀, rfl⟩
      rw [Finset.card_image_of_injective _ hinj_e, Sw.2.1 b₀ hb₀]
    · rcases Finset.mem_image.1 hb₁ with ⟨b₁₀, hb₁₀, rfl⟩
      rcases Finset.mem_image.1 hb₂ with ⟨b₂₀, hb₂₀, rfl⟩
      rcases Finset.mem_image.1 hu₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.1 hu₂ with ⟨i₂, hi₂, hi_eq⟩
      rcases Finset.mem_image.1 hv₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.1 hv₂ with ⟨j₂, hj₂, hj_eq⟩
      have hi12 : i₂ = i₁ := hinj_e hi_eq
      have hj12 : j₂ = j₁ := hinj_e hj_eq
      rw [hi12] at hi₂; rw [hj12] at hj₂
      by_contra huv
      have hij : i₁ ≠ j₁ := fun h => huv (congrArg (fun k => (eW k).1) h)
      have hbeq : b₁₀ = b₂₀ := (Sw.2.2 i₁ j₁ hij).unique ⟨hb₁₀, hi₁, hj₁⟩ ⟨hb₂₀, hi₂, hj₂⟩
      exact hne (by rw [hbeq])
  have hQ_card : Q.card = Sw.1.card := by
    refine Finset.card_image_of_injective _ fun b₁ b₂ h => ?_
    ext i
    have := Finset.ext_iff.1 h (eW i).1
    simp only [Finset.mem_image] at this
    constructor
    · intro hi; rcases this.1 ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [hinj_e hji] at hj
    · intro hi; rcases this.2 ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [hinj_e hji] at hj
  refine ⟨hQ_part, by rw [hQ_card, card_sts_six Sw], fun v hv => ?_, fun v hv => ?_⟩
  · have hrep_eq : repCount Q v = repCount Sw.1 (eW.symm ⟨v, hv⟩) := by
      unfold repCount
      refine Finset.card_bij (fun b _ => b.preimage (fun i => (eW i).1) (hinj_e.injOn)) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        rcases Finset.mem_image.1 hb.1 with ⟨b₀, hb₀, rfl⟩
        have hpre : (b₀.image fun i => (eW i).1).preimage (fun i => (eW i).1) (hinj_e.injOn) = b₀ := by
          ext i; simp only [Finset.mem_preimage, Finset.mem_image]
          exact ⟨fun ⟨j, hj, hji⟩ => hinj_e hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
        rw [hpre]
        refine ⟨hb₀, ?_⟩
        rcases Finset.mem_image.1 hb.2 with ⟨i, hi, hiv⟩
        have : i = eW.symm ⟨v, hv⟩ := eW.injective (Subtype.ext (by simpa using hiv))
        rwa [← this]
      · intro b₁ hb₁ b₂ hb₂ heq
        rcases Finset.mem_image.1 (Finset.mem_filter.1 hb₁).1 with ⟨b₁₀, _, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_filter.1 hb₂).1 with ⟨b₂₀, _, rfl⟩
        have hpre : ∀ b₀ : Finset (Fin w),
            (b₀.image fun i => (eW i).1).preimage (fun i => (eW i).1) (hinj_e.injOn) = b₀ := fun b₀ => by
          ext i; simp only [Finset.mem_preimage, Finset.mem_image]
          exact ⟨fun ⟨j, hj, hji⟩ => hinj_e hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
        rw [hpre, hpre] at heq; rw [heq]
      · intro b₀ hb₀
        rw [Finset.mem_filter] at hb₀
        refine ⟨b₀.image fun i => (eW i).1,
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hb₀.1,
            Finset.mem_image.2 ⟨eW.symm ⟨v, hv⟩, hb₀.2, by simp⟩⟩, ?_⟩
        ext i; simp only [Finset.mem_preimage, Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => hinj_e hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    rw [hrep_eq, repCount_sts Sw]
  · unfold repCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hvb
    rcases Finset.mem_image.1 hb with ⟨b₀, _, rfl⟩
    rcases Finset.mem_image.1 hvb with ⟨i, _, rfl⟩
    exact hv (eW i).2

/-- For any fixed `w`-subset `W ⊆ Fin n`, `uProb (IsSubsystem · W)` equals the sum of
`uProb (embed Q ⊆ ·)` over all `Q : SteinerTripleSystem w`. -/
lemma uProb_isSubsystem_eq_sum {n w : ℕ} (W : Finset (Fin n)) (_hW : W.card = w)
    (eW : Fin w ≃ {x : Fin n // x ∈ W}) :
    uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) =
      ∑ Sw : SteinerTripleSystem w,
        uProb (fun S : SteinerTripleSystem n => (Sw.1.image fun b => b.image fun i => (eW i).1) ⊆ S.1) := by
  unfold uProb
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  -- Biject `{S // IsSubsystem S.1 W}` with `Σ Sw : SteinerTripleSystem w, {S // embed Sw ⊆ S.1}`!
  let embed : SteinerTripleSystem w → Finset (Finset (Fin n)) :=
    fun Sw => Sw.1.image fun b => b.image fun i => (eW i).1
  have hinj_e : Function.Injective (fun i : Fin w => (eW i).1) :=
    fun i j h => eW.injective (Subtype.ext h)
  -- Key: `embed Sw ⊆ S.1` implies `IsSubsystem S.1 W` AND `restrict(S, W) = Sw`!
  have hsub_of_embed : ∀ (S : SteinerTripleSystem n) (Sw : SteinerTripleSystem w),
      embed Sw ⊆ S.1 → IsSubsystem S.1 W := by
    intro S Sw hmem u hu v hv huv
    have hij : eW.symm ⟨u, hu⟩ ≠ eW.symm ⟨v, hv⟩ := fun h =>
      huv (congrArg Subtype.val (eW.symm.injective h))
    obtain ⟨b₀, ⟨hb₀, hi, hj⟩, _⟩ := Sw.2.2 (eW.symm ⟨u, hu⟩) (eW.symm ⟨v, hv⟩) hij
    refine ⟨b₀.image fun i => (eW i).1, hmem (Finset.mem_image_of_mem _ hb₀),
      Finset.mem_image.2 ⟨eW.symm ⟨u, hu⟩, hi, by simp⟩,
      Finset.mem_image.2 ⟨eW.symm ⟨v, hv⟩, hj, by simp⟩, fun x hx => ?_⟩
    rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact (eW k).2
  have huniq_Sw : ∀ (S : SteinerTripleSystem n) (Sw₁ Sw₂ : SteinerTripleSystem w),
      embed Sw₁ ⊆ S.1 → embed Sw₂ ⊆ S.1 → Sw₁ = Sw₂ := by
    intro S Sw₁ Sw₂ h₁ h₂
    apply Subtype.ext
    have hsub : ∀ A B : SteinerTripleSystem w, embed A ⊆ S.1 → embed B ⊆ S.1 → A.1 ⊆ B.1 := by
      intro A B hA hB b₀ hb₀
      have hc3 := A.2.1 b₀ hb₀
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < b₀.card)
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < b₀.card) i
      obtain ⟨b₁, ⟨hb₁, hi₁, hj₁⟩, _⟩ := B.2.2 i j hji.symm
      have heq : b₀.image (fun k => (eW k).1) = b₁.image (fun k => (eW k).1) :=
        (S.2.2 (eW i).1 (eW j).1 (hinj_e.ne hji.symm)).unique
          ⟨hA (Finset.mem_image_of_mem _ hb₀), Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj⟩
          ⟨hB (Finset.mem_image_of_mem _ hb₁), Finset.mem_image_of_mem _ hi₁, Finset.mem_image_of_mem _ hj₁⟩
      have hb01 : b₀ = b₁ := by
        ext k
        have := Finset.ext_iff.1 heq (eW k).1
        simp only [Finset.mem_image] at this
        exact ⟨fun hk => by rcases this.1 ⟨k, hk, rfl⟩ with ⟨l, hl, hlk⟩; rwa [hinj_e hlk] at hl,
          fun hk => by rcases this.2 ⟨k, hk, rfl⟩ with ⟨l, hl, hlk⟩; rwa [hinj_e hlk] at hl⟩
      rwa [hb01]
    exact Finset.Subset.antisymm (hsub Sw₁ Sw₂ h₁ h₂) (hsub Sw₂ Sw₁ h₂ h₁)
  -- Build equivalence with Sigma type!
  let toSig : {S : SteinerTripleSystem n // IsSubsystem S.1 W} →
      Σ Sw : SteinerTripleSystem w, {S : SteinerTripleSystem n // embed Sw ⊆ S.1} := fun ⟨S, hsub⟩ =>
    let Sw : SteinerTripleSystem w :=
      ⟨(S.1.filter fun b => b ⊆ W).image fun b => Finset.univ.filter fun i : Fin w => (eW i).1 ∈ b,
        ⟨fun b' hb' => by
          rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
          have hbS := (Finset.mem_filter.1 hb).1
          have hbW := (Finset.mem_filter.1 hb).2
          rw [← S.2.1 b hbS]
          refine Finset.card_bij (fun i _ => (eW i).1)
            (fun i hi => (Finset.mem_filter.1 hi).2)
            (fun i _ j _ h => hinj_e h)
            (fun x hx => ⟨eW.symm ⟨x, hbW hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hx]⟩, by simp⟩),
        fun i j hij => by
          obtain ⟨b, hbS, hi, hj, hbW⟩ := hsub (eW i).1 (eW i).2 (eW j).1 (eW j).2 (hinj_e.ne hij)
          refine ⟨Finset.univ.filter fun k : Fin w => (eW k).1 ∈ b,
            ⟨Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbW⟩, rfl⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
          rintro b' ⟨hb', hi', hj'⟩
          rcases Finset.mem_image.1 hb' with ⟨b₁, hb₁, rfl⟩
          have hbeq : b₁ = b := (S.2.2 (eW i).1 (eW j).1 (hinj_e.ne hij)).unique
            ⟨(Finset.mem_filter.1 hb₁).1, (Finset.mem_filter.1 hi').2, (Finset.mem_filter.1 hj').2⟩
            ⟨hbS, hi, hj⟩
          rw [hbeq]⟩⟩
    ⟨Sw, ⟨S, fun b hb => by
      rcases Finset.mem_image.1 hb with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.1 hb₀ with ⟨b₁, hb₁, rfl⟩
      have hb₁S := (Finset.mem_filter.1 hb₁).1
      have hb₁W := (Finset.mem_filter.1 hb₁).2
      have heq : (Finset.univ.filter fun i : Fin w => (eW i).1 ∈ b₁).image (fun i => (eW i).1) = b₁ := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨eW.symm ⟨x, hb₁W hx⟩, by simp [hx], by simp⟩⟩
      rwa [heq]⟩⟩
  let ofSig : (Σ Sw : SteinerTripleSystem w, {S : SteinerTripleSystem n // embed Sw ⊆ S.1}) →
      {S : SteinerTripleSystem n // IsSubsystem S.1 W} := fun ⟨Sw, ⟨S, hmem⟩⟩ =>
    ⟨S, hsub_of_embed S Sw hmem⟩
  have e : {S : SteinerTripleSystem n // IsSubsystem S.1 W} ≃
      Σ Sw : SteinerTripleSystem w, {S : SteinerTripleSystem n // embed Sw ⊆ S.1} :=
    { toFun := toSig
      invFun := ofSig
      left_inv := fun ⟨S, _⟩ => rfl
      right_inv := fun ⟨Sw, ⟨S, hmem⟩⟩ => by
        have hSw_eq : (toSig ⟨S, hsub_of_embed S Sw hmem⟩).1 = Sw :=
          huniq_Sw S _ Sw (toSig ⟨S, hsub_of_embed S Sw hmem⟩).2.2 hmem
        have hS_eq : (toSig ⟨S, hsub_of_embed S Sw hmem⟩).2.1 = S := rfl
        rcases h : toSig ⟨S, hsub_of_embed S Sw hmem⟩ with ⟨Sw', ⟨S', hmem'⟩⟩
        rw [h] at hSw_eq hS_eq
        dsimp only at hSw_eq hS_eq
        subst hSw_eq; subst hS_eq; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun Sw _ => (Nat.card_eq_fintype_card).symm

/-! ### 1. Regime I: Exact order-9 first moment and Bonferroni second moment -/

/-- Exact order-9 expectation: `E[X_9] * n^3 → 1 / 432` along admissible orders. -/
theorem regime_I_order9_mean :
    Tendsto (fun n => uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ)) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) := by
  obtain ⟨ε, hε_tend, hcor⟩ := TdHost.Main.cor_1_4_partial (1 / 301) (by norm_num)
  -- Show `(E[X_9] * n^3) / ((n.choose 9 * 840) / n^9) → 1`, and `(n.choose 9 * 840) / n^9 → 1 / 432`!
  have hmain : Tendsto (fun n : ℕ => ((n.choose 9 : ℝ) * 840) / (n : ℝ) ^ 9) atTop (𝓝 (1 / 432)) := by
    have hdesc : Tendsto (fun n : ℕ => (n.descFactorial 9 : ℝ) / (n : ℝ) ^ 9) atTop (𝓝 1) := by
      -- `n.descFactorial 9 = ∏ i ∈ range 9, (n - i)`
      have hprod : ∀ n : ℕ, 9 ≤ n → (n.descFactorial 9 : ℝ) / (n : ℝ) ^ 9 =
          ∏ i ∈ Finset.range 9, (1 - (i : ℝ) / (n : ℝ)) := by
        intro n hn
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
          show (n : ℝ) ^ 9 = ∏ _i ∈ Finset.range 9, (n : ℝ) by simp]
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi9 : i < 9 := Finset.mem_range.1 hi
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub (by omega : i ≤ n)]
        field_simp
      have ht : ∀ k : ℕ, Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.prod_range_succ]
          have hm : Tendsto (fun n : ℕ => 1 - (m : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          simpa using ih.mul hm
      exact (ht 9).congr' (by filter_upwards [eventually_ge_atTop 9] with n hn using (hprod n hn).symm)
    have hrewrite : ∀ n : ℕ, ((n.choose 9 : ℝ) * 840) / (n : ℝ) ^ 9 =
        ((n.descFactorial 9 : ℝ) / (n : ℝ) ^ 9) * (1 / 432 : ℝ) := by
      intro n
      have hch : (n.choose 9 : ℝ) * ((9 : ℕ).factorial : ℝ) = (n.descFactorial 9 : ℝ) := by
        have hnat : n.choose 9 * (9 : ℕ).factorial = n.descFactorial 9 := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact_mod_cast hnat
      have h9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num
      rw [h9] at hch
      have : (n.choose 9 : ℝ) = (n.descFactorial 9 : ℝ) / 362880 := by linarith
      rw [this]; ring
    simp_rw [hrewrite]
    simpa using hdesc.mul_const (1 / 432 : ℝ)
  -- Now compare `uExp X_9 * n^3` with `(n.choose 9 * 840) / n^9` using `cor_1_4_partial`!
  have hdiff : Tendsto (fun n : ℕ =>
      uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ)) * (n : ℝ) ^ 3 -
        ((n.choose 9 : ℝ) * 840) / (n : ℝ) ^ 9) orders (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    -- For large `n`, `4 ≤ (1/2) n^{1/301}`, `|exp(144/n - 432/n^2 - t3/n) - 1| ≤ δ / 4`, and `ε n ≤ δ / 4`!
    have hpow_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 301 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev_rep : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ) := by
      filter_upwards [hpow_atTop.eventually_ge_atTop 8] with n hn; linarith
    have hev_eps : ∀ᶠ n : ℕ in atTop, |ε n| < min (δ / 4) (1 / 2) := by
      have := Metric.tendsto_nhds.1 hε_tend (min (δ / 4) (1 / 2)) (by positivity)
      filter_upwards [this] with n hn; simpa [Real.dist_eq] using hn
    have hev_exp : ∀ᶠ n : ℕ in atTop,
        ∀ x : ℝ, |x| ≤ 700 / (n : ℝ) → |Real.exp x - 1| ≤ min (δ / 4) (1 / 2) := by
      have h0 : Tendsto (fun n : ℕ => (700 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcont : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hcont (min (δ / 4) (1 / 2)) (by positivity)
      filter_upwards [Metric.tendsto_nhds.1 h0 η hη_pos] with n hn x hx
      rw [Real.dist_eq, sub_zero] at hn
      have hxlt : dist x 0 < η := by
        rw [Real.dist_eq, sub_zero]
        exact hx.trans_lt ((le_abs_self _).trans_lt hn)
      have := hη hxlt
      simpa [Real.dist_eq, Real.exp_zero] using this.le
    rw [orders, eventually_inf_principal]
    filter_upwards [hev_rep, hev_eps, hev_exp, eventually_ge_atTop 10] with n hrep heps hexp hn10 hadm
    rw [Real.dist_eq, sub_zero]
    rw [uExp_subsystemCount]
    have hterm : ∀ W ∈ Finset.univ.powersetCard 9,
        |uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) * (n : ℝ) ^ 3 -
          (840 : ℝ) / (n : ℝ) ^ 9| ≤ 840 * (δ / 2 + δ / 4) / (n : ℝ) ^ 9 := by
      intro W hW
      have hWcard : W.card = 9 := (Finset.mem_powersetCard.1 hW).2
      let eW : Fin 9 ≃ {x : Fin n // x ∈ W} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
      rw [uProb_isSubsystem_eq_sum W hWcard eW, Finset.sum_mul]
      have h840 : (840 : ℝ) / (n : ℝ) ^ 9 =
          ∑ _Sw : SteinerTripleSystem 9, ((n : ℝ) ^ 9)⁻¹ := by
        have hcard9 : Fintype.card (SteinerTripleSystem 9) = 840 := stsCount_nine
        rw [Finset.sum_const, Finset.card_univ, hcard9, nsmul_eq_mul, div_eq_mul_inv]
        norm_num
      rw [h840, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_Sw : ∀ Sw : SteinerTripleSystem 9,
          |uProb (fun S : SteinerTripleSystem n => (Sw.1.image fun b => b.image fun i => (eW i).1) ⊆ S.1) *
            (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹| ≤ (δ / 2 + δ / 4) / (n : ℝ) ^ 9 := by
        intro Sw
        let Q := Sw.1.image fun b => b.image fun i => (eW i).1
        obtain ⟨hQpart, hQcard6, hQrepW, hQrepOut⟩ := embed_sts_partial W hWcard eW Sw
        have hQcard : Q.card = 12 := by change 6 * Q.card = 9 * (9 - 1) at hQcard6; omega
        have hQrep : ∀ v : Fin n, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ) := by
          intro v
          by_cases hv : v ∈ W
          · have : repCount Q v = 4 := by
              have h := hQrepW v hv; change 2 * repCount Q v = 9 - 1 at h; omega
            rw [this]; exact_mod_cast hrep
          · rw [hQrepOut v hv, Nat.cast_zero]; positivity
        have hc := hcor n hadm Q hQpart hQrep
        rw [← uProb_contain_eq_tdHost] at hc
        set ex := 1 / (n : ℝ) * ∑ v : Fin n, (PalomarTdHost.repCount Q v : ℝ) ^ 2 -
          3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 - (PalomarTdHost.t3 (PalomarTdHost.coverGraph Q) : ℝ) / n
        have hpt : PalomarTdHost.partialTerm Q = ((n : ℝ) ^ 12)⁻¹ * Real.exp ex := by
          unfold PalomarTdHost.partialTerm; congr 1; rw [hQcard]
        have hex_abs : |ex| ≤ 700 / (n : ℝ) := by
          have hsum_r : ∑ v : Fin n, (PalomarTdHost.repCount Q v : ℝ) ^ 2 = 144 := by
            have h1 : ∀ v : Fin n, (PalomarTdHost.repCount Q v : ℝ) ^ 2 = if v ∈ W then 16 else 0 := by
              intro v; rw [← repCount_eq_tdHost]
              split_ifs with hv
              · have : repCount Q v = 4 := by
                  have h := hQrepW v hv; change 2 * repCount Q v = 9 - 1 at h; omega
                rw [this]; norm_num
              · rw [hQrepOut v hv]; norm_num
            simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hWcard, nsmul_eq_mul]
            norm_num
          have ht3_le : (PalomarTdHost.t3 (PalomarTdHost.coverGraph Q) : ℝ) ≤ 84 := by
            have hsub : ((Finset.univ.powersetCard 3).filter fun T : Finset (Fin n) =>
                ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (PalomarTdHost.coverGraph Q).Adj u v) ⊆ W.powersetCard 3 := by
              intro T hT
              rw [Finset.mem_filter] at hT
              have hT3 := (Finset.mem_powersetCard.1 hT.1).2
              refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, hT3⟩
              obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) x
              obtain ⟨_, b, hb, hx', _⟩ := hT.2 x hx y hy hyx.symm
              rcases Finset.mem_image.1 hb with ⟨b₀, _, rfl⟩
              rcases Finset.mem_image.1 hx' with ⟨i, _, rfl⟩
              exact (eW i).2
            have hc_le := Finset.card_le_card hsub
            rw [Finset.card_powersetCard, hWcard] at hc_le
            have h93 : (9 : ℕ).choose 3 = 84 := by decide
            rw [h93] at hc_le
            exact_mod_cast hc_le
          have h3b : 3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 432 / (n : ℝ) := by
            rw [hQcard]
            have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            calc 3 * (12 : ℝ) ^ 2 / (n : ℝ) ^ 2 = 432 / (n : ℝ) ^ 2 := by ring
              _ ≤ 432 / (n : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) this
          have h1 : |ex| ≤ 144 / (n : ℝ) + 432 / (n : ℝ) + 84 / (n : ℝ) := by
            dsimp only [ex]; rw [hsum_r, one_div_mul_eq_div]
            have hnn0 : 0 ≤ 144 / (n : ℝ) := by positivity
            have hnn1 : 0 ≤ 3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
            have hnn2 : 0 ≤ (PalomarTdHost.t3 (PalomarTdHost.coverGraph Q) : ℝ) / (n : ℝ) := by positivity
            have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [abs_le]
            constructor <;> linarith [div_le_div_of_nonneg_right ht3_le hnr_pos.le]
          have hsum700 : 144 / (n : ℝ) + 432 / (n : ℝ) + 84 / (n : ℝ) = 660 / (n : ℝ) := by ring
          have h660 : 660 / (n : ℝ) ≤ 700 / (n : ℝ) := by gcongr; norm_num
          linarith
        have hexp_err := hexp ex hex_abs
        -- Combine `|p / (n^{-12} exp ex) - 1| ≤ ε n` and `|exp ex - 1| ≤ min(δ/4, 1/2)`!
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hpt_pos : 0 < PalomarTdHost.partialTerm Q := by rw [hpt]; positivity
        have h1 : |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| ≤
            ε n * PalomarTdHost.partialTerm Q := by
          refine (div_le_iff₀ hpt_pos).1 ?_
          have hdiv : |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| /
              PalomarTdHost.partialTerm Q =
              |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) / PalomarTdHost.partialTerm Q - 1| := by
            calc |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| /
                  PalomarTdHost.partialTerm Q
                = |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| /
                  |PalomarTdHost.partialTerm Q| := by rw [abs_of_pos hpt_pos]
              _ = |(uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q) /
                  PalomarTdHost.partialTerm Q| := (abs_div _ _).symm
              _ = |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) / PalomarTdHost.partialTerm Q - 1| := by
                  rw [sub_div, div_self hpt_pos.ne']
          rw [hdiv]; exact hc
        have hexp_le2 : Real.exp ex ≤ 2 := by
          have := (abs_sub_le_iff.1 hexp_err).1
          linarith [min_le_right (δ / 4) (1 / 2)]
        have hε_le : ε n ≤ δ / 4 := (le_abs_self _).trans (heps.le.trans (min_le_left _ _))
        have hexp_le_d : |Real.exp ex - 1| ≤ δ / 4 := hexp_err.trans (min_le_left _ _)
        have htri : |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹| ≤
            |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| * (n : ℝ) ^ 3 +
            |PalomarTdHost.partialTerm Q * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹| := by
          have hsub : uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹ =
              (uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q) * (n : ℝ) ^ 3 +
              (PalomarTdHost.partialTerm Q * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹) := by ring
          rw [hsub]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
        have hpow_eq : ((n : ℝ) ^ 12)⁻¹ * (n : ℝ) ^ 3 = ((n : ℝ) ^ 9)⁻¹ := by field_simp
        have hpartA : |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) - PalomarTdHost.partialTerm Q| * (n : ℝ) ^ 3 ≤
            (δ / 2) / (n : ℝ) ^ 9 := by
          have hε_nn : 0 ≤ ε n :=
            (abs_nonneg (uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) / PalomarTdHost.partialTerm Q - 1)).trans hc
          calc _ ≤ (ε n * (((n : ℝ) ^ 12)⁻¹ * Real.exp ex)) * (n : ℝ) ^ 3 := by
                rw [← hpt]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (ε n * Real.exp ex) * ((n : ℝ) ^ 9)⁻¹ := by rw [← hpow_eq]; ring
            _ ≤ ((δ / 4) * 2) * ((n : ℝ) ^ 9)⁻¹ := by gcongr
            _ = (δ / 2) / (n : ℝ) ^ 9 := by ring
        have hpartB : |PalomarTdHost.partialTerm Q * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹| ≤ (δ / 4) / (n : ℝ) ^ 9 := by
          rw [hpt, show ((n : ℝ) ^ 12)⁻¹ * Real.exp ex * (n : ℝ) ^ 3 - ((n : ℝ) ^ 9)⁻¹ =
            ((n : ℝ) ^ 9)⁻¹ * (Real.exp ex - 1) by rw [← hpow_eq]; ring]
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) ^ 9)⁻¹), div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right hexp_le_d (by positivity)
        have hadd : (δ / 2) / (n : ℝ) ^ 9 + (δ / 4) / (n : ℝ) ^ 9 = (δ / 2 + δ / 4) / (n : ℝ) ^ 9 := by ring
        linarith
      refine (Finset.sum_le_sum fun Sw _ => hper_Sw Sw).trans_eq ?_
      have hcard9 : Fintype.card (SteinerTripleSystem 9) = 840 := stsCount_nine
      rw [Finset.sum_const, Finset.card_univ, hcard9, nsmul_eq_mul]
      ring
    -- Sum `hterm` over `W ∈ univ.powersetCard 9`!
    have hcard_p : (Finset.univ.powersetCard 9 : Finset (Finset (Fin n))).card = n.choose 9 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hrhs_sum : ((n.choose 9 : ℝ) * 840) / (n : ℝ) ^ 9 =
        ∑ _W ∈ (Finset.univ.powersetCard 9 : Finset (Finset (Fin n))), (840 : ℝ) / (n : ℝ) ^ 9 := by
      rw [Finset.sum_const, hcard_p, nsmul_eq_mul]; ring
    rw [Finset.sum_mul, hrhs_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine (Finset.sum_le_sum hterm).trans_lt ?_
    rw [Finset.sum_const, hcard_p, nsmul_eq_mul]
    have hch_le : (n.choose 9 : ℝ) * 840 ≤ (n : ℝ) ^ 9 := by
      have h1 : (n.choose 9 : ℝ) * (362880 : ℝ) ≤ (n : ℝ) ^ 9 := by
        have hnat : n.choose 9 * (9 : ℕ).factorial ≤ n ^ 9 := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n 9
        have h9 : (9 : ℕ).factorial = 362880 := by decide
        rw [h9] at hnat; exact_mod_cast hnat
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 9)]
    have hn9_pos : (0 : ℝ) < (n : ℝ) ^ 9 := by positivity
    calc (n.choose 9 : ℝ) * (840 * (δ / 2 + δ / 4) / (n : ℝ) ^ 9)
        = ((n.choose 9 : ℝ) * 840 / (n : ℝ) ^ 9) * (3 * δ / 4) := by ring
      _ ≤ 1 * (3 * δ / 4) := by
          gcongr
          exact (div_le_one hn9_pos).2 hch_le
      _ < δ := by linarith
  have hcomb := hdiff.add (hmain.mono_left inf_le_left)
  simpa using hcomb

/-- **Bonferroni second moment for order 9:** `E[X_9 (X_9 - 1)] = O(n^{-6})`. -/
theorem regime_I_order9_second_moment :
    ∃ C : ℝ, ∀ᶠ n in orders,
      uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1)) ≤
        C / (n : ℝ) ^ 6 := by
  obtain ⟨n₀, hunif⟩ := uniform_partial_upper
  have hpow_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 301 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hev_rep : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ) := by
    filter_upwards [hpow_atTop.eventually_ge_atTop 16] with n hn; linarith
  refine ⟨3 * (840 : ℝ) ^ 2 * 2 * Real.exp 1, ?_⟩
  rw [orders, eventually_inf_principal]
  filter_upwards [hev_rep, eventually_ge_atTop (max n₀ 2000)] with n hrep hn hadm
  have hn0 : n₀ ≤ n := le_of_max_le_left hn
  have hn2000 : 2000 ≤ n := le_of_max_le_right hn
  -- Write `X_9 (X_9 - 1) = ∑_{(W₁, W₂) off-diag} 1_{W₁, W₂ subsystems of S}`!
  let P9 := (Finset.univ : Finset (Fin n)).powersetCard 9
  let Pairs := (P9 ×ˢ P9).filter fun p => p.1 ≠ p.2 ∧ ((p.1 ∩ p.2).card = 0 ∨ (p.1 ∩ p.2).card = 1 ∨ (p.1 ∩ p.2).card = 3)
  have hlin : uExp (fun S : SteinerTripleSystem n => (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1)) =
      ∑ p ∈ Pairs, uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 p.1 ∧ IsSubsystem S.1 p.2) := by
    unfold uExp uProb
    rw [← Finset.sum_div]
    congr 1
    have hper_S : ∀ S : SteinerTripleSystem n,
        (subsystemCount S 9 : ℝ) * ((subsystemCount S 9 : ℝ) - 1) =
        ∑ p ∈ Pairs, if IsSubsystem S.1 p.1 ∧ IsSubsystem S.1 p.2 then (1 : ℝ) else 0 := by
      intro S
      let sub9 := subsystemsOfOrder S 9
      have hcard_off : ((sub9 ×ˢ sub9).filter fun p => p.1 ≠ p.2).card = sub9.card * (sub9.card - 1) := by
        have hdiag : (sub9 ×ˢ sub9).filter (fun p => p.1 = p.2) = sub9.image (fun x => (x, x)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩,
            fun ⟨x, hx, h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨hx, hx⟩, rfl⟩⟩
        have hdisj : Disjoint ((sub9 ×ˢ sub9).filter fun p => p.1 ≠ p.2) ((sub9 ×ˢ sub9).filter fun p => p.1 = p.2) := by
          rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
        have hunion : ((sub9 ×ˢ sub9).filter fun p => p.1 ≠ p.2) ∪ ((sub9 ×ˢ sub9).filter fun p => p.1 = p.2) = sub9 ×ˢ sub9 := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_product, hdiag, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at hsum
        rcases Nat.eq_zero_or_pos sub9.card with h0 | hpos
        · rw [h0] at hsum ⊢; simp only [Nat.zero_sub, mul_zero] at hsum ⊢; omega
        · zify [hpos] at hsum ⊢; nlinarith
      have heq_set : (sub9 ×ˢ sub9).filter (fun p => p.1 ≠ p.2) =
          Pairs.filter (fun p => IsSubsystem S.1 p.1 ∧ IsSubsystem S.1 p.2) := by
        ext ⟨W₁, W₂⟩
        simp only [sub9, subsystemsOfOrder, Pairs, P9, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hW₁, hs₁⟩, ⟨hW₂, hs₂⟩⟩, hne⟩
          have hc₁ := (Finset.mem_powersetCard.1 hW₁).2
          have hc₂ := (Finset.mem_powersetCard.1 hW₂).2
          exact ⟨⟨⟨hW₁, hW₂⟩, hne, subsystem_inter_nine_card S hs₁ hs₂ hc₁ hc₂ hne⟩, hs₁, hs₂⟩
        · rintro ⟨⟨⟨hW₁, hW₂⟩, hne, _⟩, hs₁, hs₂⟩
          exact ⟨⟨⟨hW₁, hs₁⟩, ⟨hW₂, hs₂⟩⟩, hne⟩
      have hcast : ((sub9.card * (sub9.card - 1) : ℕ) : ℝ) = (sub9.card : ℝ) * ((sub9.card : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos sub9.card with h0 | hpos
        · simp [h0]
        · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
      change (sub9.card : ℝ) * ((sub9.card : ℝ) - 1) = _
      rw [← hcast, ← hcard_off, heq_set, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl fun S _ => hper_S S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hlin]
  -- Bound each pair `p = (W₁, W₂) ∈ Pairs`!
  have hper_pair : ∀ p ∈ Pairs,
      uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 p.1 ∧ IsSubsystem S.1 p.2) ≤
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) := by
    intro ⟨W₁, W₂⟩ hp
    have hp' := Finset.mem_filter.1 hp
    have hW₁ := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp'.1).1).2
    have hW₂ := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp'.1).2).2
    have hk_cases := hp'.2.2
    let e₁ : Fin 9 ≃ {x : Fin n // x ∈ W₁} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW₁])).symm
    let e₂ : Fin 9 ≃ {x : Fin n // x ∈ W₂} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW₂])).symm
    let emb₁ : SteinerTripleSystem 9 → Finset (Finset (Fin n)) := fun Q => Q.1.image fun b => b.image fun i => (e₁ i).1
    let emb₂ : SteinerTripleSystem 9 → Finset (Finset (Fin n)) := fun Q => Q.1.image fun b => b.image fun i => (e₂ i).1
    -- Union bound over all `(Q₁, Q₂)` such that `emb₁ Q₁ ∪ emb₂ Q₂` is a partial STS!
    let Good := (Finset.univ : Finset (SteinerTripleSystem 9 × SteinerTripleSystem 9)).filter
      fun q => PalomarTdHost.IsPartialSTS (emb₁ q.1 ∪ emb₂ q.2)
    have hsub_ev : ∀ S : SteinerTripleSystem n, IsSubsystem S.1 W₁ ∧ IsSubsystem S.1 W₂ →
        ∃ q ∈ Good, (emb₁ q.1 ∪ emb₂ q.2) ⊆ S.1 := by
      intro S ⟨hs₁, hs₂⟩
      -- Extract `Q₁` and `Q₂` from `S` on `W₁` and `W₂`!
      have hex : ∀ (W : Finset (Fin n)) (eW : Fin 9 ≃ {x : Fin n // x ∈ W}), IsSubsystem S.1 W →
          ∃ Q : SteinerTripleSystem 9, (Q.1.image fun b => b.image fun i => (eW i).1) ⊆ S.1 := by
        intro W eW hs
        have hinj : Function.Injective (fun i : Fin 9 => (eW i).1) := fun i j h => eW.injective (Subtype.ext h)
        refine ⟨⟨(S.1.filter fun b => b ⊆ W).image fun b => Finset.univ.filter fun i : Fin 9 => (eW i).1 ∈ b,
          ⟨fun b' hb' => by
            rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
            have hbS := (Finset.mem_filter.1 hb).1
            have hbW := (Finset.mem_filter.1 hb).2
            rw [← S.2.1 b hbS]
            exact Finset.card_bij (fun i _ => (eW i).1) (fun i hi => (Finset.mem_filter.1 hi).2)
              (fun i _ j _ h => hinj h)
              (fun x hx => ⟨eW.symm ⟨x, hbW hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hx]⟩, by simp⟩),
          fun i j hij => by
            obtain ⟨b, hbS, hi, hj, hbW⟩ := hs (eW i).1 (eW i).2 (eW j).1 (eW j).2 (hinj.ne hij)
            refine ⟨Finset.univ.filter fun k : Fin 9 => (eW k).1 ∈ b,
              ⟨Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbW⟩, rfl⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
            rintro b' ⟨hb', hi', hj'⟩
            rcases Finset.mem_image.1 hb' with ⟨b₁, hb₁, rfl⟩
            rw [(S.2.2 (eW i).1 (eW j).1 (hinj.ne hij)).unique
              ⟨(Finset.mem_filter.1 hb₁).1, (Finset.mem_filter.1 hi').2, (Finset.mem_filter.1 hj').2⟩
              ⟨hbS, hi, hj⟩]⟩⟩, fun b hb => by
          rcases Finset.mem_image.1 hb with ⟨b₀, hb₀, rfl⟩
          rcases Finset.mem_image.1 hb₀ with ⟨b₁, hb₁, rfl⟩
          have hb₁S := (Finset.mem_filter.1 hb₁).1
          have hb₁W := (Finset.mem_filter.1 hb₁).2
          have heq : (Finset.univ.filter fun i : Fin 9 => (eW i).1 ∈ b₁).image (fun i => (eW i).1) = b₁ := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨eW.symm ⟨x, hb₁W hx⟩, by simp [hx], by simp⟩⟩
          rwa [heq]⟩
      obtain ⟨Q₁, hQ₁⟩ := hex W₁ e₁ hs₁
      obtain ⟨Q₂, hQ₂⟩ := hex W₂ e₂ hs₂
      have hunion_sub : emb₁ Q₁ ∪ emb₂ Q₂ ⊆ S.1 := Finset.union_subset hQ₁ hQ₂
      have hpart : PalomarTdHost.IsPartialSTS (emb₁ Q₁ ∪ emb₂ Q₂) :=
        ⟨fun b hb => S.2.1 b (hunion_sub hb), fun b₁ hb₁ b₂ hb₂ hne u v hu₁ hu₂ hv₁ hv₂ => by
          by_contra huv
          exact hne ((S.2.2 u v huv).unique ⟨hunion_sub hb₁, hu₁, hv₁⟩ ⟨hunion_sub hb₂, hu₂, hv₂⟩)⟩
      exact ⟨(Q₁, Q₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hpart⟩, hunion_sub⟩
    have hunion_bound :
        uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W₁ ∧ IsSubsystem S.1 W₂) ≤
        ∑ q ∈ Good, uProb (fun S : SteinerTripleSystem n => (emb₁ q.1 ∪ emb₂ q.2) ⊆ S.1) := by
      unfold uProb
      rw [← Finset.sum_div]
      gcongr
      rw [← Nat.cast_sum]
      norm_cast
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card (s := Finset.univ.filter fun S : SteinerTripleSystem n =>
        IsSubsystem S.1 W₁ ∧ IsSubsystem S.1 W₂)
        (t := Good.biUnion fun q => Finset.univ.filter fun S : SteinerTripleSystem n =>
          (emb₁ q.1 ∪ emb₂ q.2) ⊆ S.1) fun S hS => ?_).trans Finset.card_biUnion_le
      obtain ⟨q, hq, hsub⟩ := hsub_ev S (Finset.mem_filter.1 hS).2
      exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩⟩
    refine hunion_bound.trans ?_
    have hper_q : ∀ q ∈ Good,
        uProb (fun S : SteinerTripleSystem n => (emb₁ q.1 ∪ emb₂ q.2) ⊆ S.1) ≤
          2 * Real.exp 1 / (n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0) := by
      intro ⟨Q₁, Q₂⟩ hq
      have hpart := (Finset.mem_filter.1 hq).2
      obtain ⟨_, hc₁, hr₁W, hr₁O⟩ := embed_sts_partial W₁ hW₁ e₁ Q₁
      obtain ⟨_, hc₂, hr₂W, hr₂O⟩ := embed_sts_partial W₂ hW₂ e₂ Q₂
      have hcard1 : (emb₁ Q₁).card = 12 := by change 6 * (emb₁ Q₁).card = 9 * (9 - 1) at hc₁; omega
      have hcard2 : (emb₂ Q₂).card = 12 := by change 6 * (emb₂ Q₂).card = 9 * (9 - 1) at hc₂; omega
      -- Every vertex has `repCount (emb₁ Q₁ ∪ emb₂ Q₂) v ≤ 8` (and `0` outside `W₁ ∪ W₂`)!
      have hrep_le : ∀ v : Fin n, repCount (emb₁ Q₁ ∪ emb₂ Q₂) v ≤
          if v ∈ W₁ ∪ W₂ then 8 else 0 := by
        intro v
        have hsub : repCount (emb₁ Q₁ ∪ emb₂ Q₂) v ≤ repCount (emb₁ Q₁) v + repCount (emb₂ Q₂) v := by
          unfold repCount; rw [Finset.filter_union]; exact Finset.card_union_le _ _
        split_ifs with hv
        · have a1 : repCount (emb₁ Q₁) v ≤ 4 := by
            by_cases h1 : v ∈ W₁
            · have h := hr₁W v h1; change 2 * repCount (emb₁ Q₁) v = 9 - 1 at h; omega
            · rw [hr₁O v h1]; omega
          have a2 : repCount (emb₂ Q₂) v ≤ 4 := by
            by_cases h2 : v ∈ W₂
            · have h := hr₂W v h2; change 2 * repCount (emb₂ Q₂) v = 9 - 1 at h; omega
            · rw [hr₂O v h2]; omega
          omega
        · rw [Finset.mem_union, not_or] at hv
          rw [hr₁O v hv.1, hr₂O v hv.2] at hsub; omega
      -- Exact intersection cardinality of blocks: `|(emb₁ Q₁) ∩ (emb₂ Q₂)| ≤ if |W₁ ∩ W₂| = 3 then 1 else 0`!
      have hinter_le : ((emb₁ Q₁) ∩ (emb₂ Q₂)).card ≤ if (W₁ ∩ W₂).card = 3 then 1 else 0 := by
        have hsub_inter : ∀ b ∈ (emb₁ Q₁) ∩ (emb₂ Q₂), b ⊆ W₁ ∩ W₂ := by
          intro b hb
          rw [Finset.mem_inter] at hb
          intro x hx
          refine Finset.mem_inter.2 ⟨?_, ?_⟩
          · rcases Finset.mem_image.1 hb.1 with ⟨b₀, _, rfl⟩
            rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact (e₁ i).2
          · rcases Finset.mem_image.1 hb.2 with ⟨b₀, _, rfl⟩
            rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact (e₂ i).2
        split_ifs with h3
        · rw [Finset.card_le_one]
          intro b₁ hb₁ b₂ hb₂
          have hc1 : b₁.card = 3 := hpart.1 b₁ (Finset.mem_union_left _ (Finset.mem_inter.1 hb₁).1)
          have hc2 : b₂.card = 3 := hpart.1 b₂ (Finset.mem_union_left _ (Finset.mem_inter.1 hb₂).1)
          have e1 : b₁ = W₁ ∩ W₂ := Finset.eq_of_subset_of_card_le (hsub_inter b₁ hb₁) (by omega)
          have e2 : b₂ = W₁ ∩ W₂ := Finset.eq_of_subset_of_card_le (hsub_inter b₂ hb₂) (by omega)
          exact e1.trans e2.symm
        · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro b hb
          have hc : b.card = 3 := hpart.1 b (Finset.mem_union_left _ (Finset.mem_inter.1 hb).1)
          have hle := Finset.card_le_card (hsub_inter b hb)
          dsimp only at hk_cases
          rcases hk_cases with h0 | h1 | h3' <;> omega
      have hunion_card : 24 - (if (W₁ ∩ W₂).card = 3 then 1 else 0) ≤ (emb₁ Q₁ ∪ emb₂ Q₂).card := by
        have h := Finset.card_union_add_card_inter (emb₁ Q₁) (emb₂ Q₂)
        omega
      have hub := hunif n hn0 hadm (emb₁ Q₁ ∪ emb₂ Q₂) hpart (fun v => by
        have h1 : (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ≤ 8 := by
          have := hrep_le v; split_ifs at this <;> exact_mod_cast (by omega : repCount _ v ≤ 8)
        exact h1.trans hrep)
      refine hub.trans ?_
      have hsum_sq : 1 / (n : ℝ) * ∑ v : Fin n, (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ^ 2 ≤ 1 := by
        have hle : ∑ v : Fin n, (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ^ 2 ≤ 18 * 64 := by
          calc ∑ v : Fin n, (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ^ 2
              ≤ ∑ v : Fin n, if v ∈ W₁ ∪ W₂ then (64 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun v _ => ?_
                have := hrep_le v
                split_ifs at this ⊢
                · have : (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ≤ 8 := by exact_mod_cast this
                  nlinarith
                · rw [Nat.le_zero.1 this]; norm_num
            _ = ((W₁ ∪ W₂).card : ℝ) * 64 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ 18 * 64 := by
                have : (W₁ ∪ W₂).card ≤ 18 := (Finset.card_union_le W₁ W₂).trans (by rw [hW₁, hW₂])
                gcongr; exact_mod_cast this
        have hnr : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2000
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        linarith
      have hpow_le : ((n : ℝ) ^ (emb₁ Q₁ ∪ emb₂ Q₂).card)⁻¹ ≤
          ((n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hunion_card
      calc 2 * ((n : ℝ) ^ (emb₁ Q₁ ∪ emb₂ Q₂).card)⁻¹ *
              Real.exp (1 / (n : ℝ) * ∑ v : Fin n, (repCount (emb₁ Q₁ ∪ emb₂ Q₂) v : ℝ) ^ 2)
          ≤ 2 * ((n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0))⁻¹ * Real.exp 1 := by
            gcongr
        _ = 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0) := by ring
    refine (Finset.sum_le_sum hper_q).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hGood_le : (Good.card : ℝ) ≤ (840 : ℝ) ^ 2 := by
      have h1 : Good.card ≤ (Finset.univ : Finset (SteinerTripleSystem 9 × SteinerTripleSystem 9)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard9 : Fintype.card (SteinerTripleSystem 9) = 840 := stsCount_nine
      rw [Finset.card_univ, Fintype.card_prod, hcard9] at h1
      have : (Good.card : ℝ) ≤ ((840 * 840 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith [show ((840 * 840 : ℕ) : ℝ) = (840 : ℝ) ^ 2 by norm_num]
    calc (Good.card : ℝ) * (2 * Real.exp 1 / (n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0))
        ≤ (840 : ℝ) ^ 2 * (2 * Real.exp 1 / (n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0)) :=
          mul_le_mul_of_nonneg_right hGood_le (by positivity)
      _ = (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (W₁ ∩ W₂).card = 3 then 1 else 0) := by ring
  -- Partition `Pairs` into `k = 0, 1, 3` and count each: `|{p ∈ Pairs | |W₁ ∩ W₂| = k}| ≤ n^(18 - k)`!
  have hcount_k : ∀ k : ℕ, k ≤ 9 →
      ((Pairs.filter fun p => (p.1 ∩ p.2).card = k).card : ℝ) ≤ (n : ℝ) ^ (18 - k) := by
    intro k hk
    -- Map `(W₁, W₂)` to `(W₁, W₁ ∩ W₂, W₂ \ W₁)`: `W₁` has `n.choose 9 ≤ n^9` choices,
    -- `W₁ ∩ W₂` is a `k`-subset of `W₁` (`9.choose k` choices — wait, even simpler:
    -- `(W₁ ∪ W₂)` has size `18 - k`, or map to `(W₁, W₂ \ W₁)`? Wait: `(W₁, W₁ ∩ W₂, W₂ \ W₁)` has
    -- `n.choose 9 * 9.choose k * n.choose (9 - k) ≤ n^9 * 9^k * n^{9-k} / ...`!
    -- Wait: to avoid the factor `9.choose k`, notice `n.choose 9 * 9.choose k * n.choose (9 - k) ≤ n^{18 - k}`
    -- because `9.choose k ≤ 9!`, wait: `n.choose 9 ≤ n^9 / 9!` and `n.choose (9-k) ≤ n^{9-k} / (9-k)!`,
    -- and `9.choose k / (9! * (9-k)!) = 1 / (k! * ((9-k)!)^2) ≤ 1`!!
    -- CHECK THAT!! `(n.choose 9) * (9.choose k) * (n.choose (9 - k)) ≤ n^{18 - k}`!!
    -- Proof in 3 lines:
    --   `n.choose 9 * 9! ≤ n^9` and `n.choose (9-k) ≤ n^{9-k}` and `9.choose k ≤ 9!`!
    --   Multiply: `n.choose 9 * 9.choose k * n.choose (9-k) ≤ n.choose 9 * 9! * n^{9-k} ≤ n^9 * n^{9-k} = n^{18-k}`!!
    have hnat : (Pairs.filter fun p => (p.1 ∩ p.2).card = k).card ≤
        n.choose 9 * (9 : ℕ).choose k * n.choose (9 - k) := by
      -- Inject into `Σ W₁ ∈ P9, Σ I ∈ W₁.powersetCard k, Finset.univ.powersetCard (9 - k)` via `(W₁, W₁ ∩ W₂, W₂ \ W₁)`!
      let T := P9.biUnion fun W₁ => (W₁.powersetCard k).biUnion fun I =>
        ((Finset.univ : Finset (Fin n)).powersetCard (9 - k)).image fun D => (W₁, I ∪ D)
      have hsub : Pairs.filter (fun p => (p.1 ∩ p.2).card = k) ⊆ T := by
        intro ⟨W₁, W₂⟩ hp
        rw [Finset.mem_filter] at hp
        have hW₁ := (Finset.mem_product.1 (Finset.mem_filter.1 hp.1).1).1
        have hW₂ := (Finset.mem_product.1 (Finset.mem_filter.1 hp.1).1).2
        have hc₂ := (Finset.mem_powersetCard.1 hW₂).2
        refine Finset.mem_biUnion.2 ⟨W₁, hW₁, Finset.mem_biUnion.2 ⟨W₁ ∩ W₂,
          Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, hp.2⟩,
          Finset.mem_image.2 ⟨W₂ \ W₁, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            have hs := Finset.card_sdiff_add_card_inter W₂ W₁
            have hk_eq : (W₁ ∩ W₂).card = k := hp.2
            have hc2' : W₂.card = 9 := hc₂
            rw [Finset.inter_comm] at hs; omega⟩, Prod.ext rfl (by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)⟩⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      refine Finset.card_biUnion_le.trans ?_
      have hinner : ∀ W₁ ∈ P9,
          ((W₁.powersetCard k).biUnion fun I =>
            ((Finset.univ : Finset (Fin n)).powersetCard (9 - k)).image fun D => (W₁, I ∪ D)).card ≤
          (9 : ℕ).choose k * n.choose (9 - k) := by
        intro W₁ hW₁
        refine Finset.card_biUnion_le.trans ?_
        have h1 : ∀ I ∈ W₁.powersetCard k,
            (((Finset.univ : Finset (Fin n)).powersetCard (9 - k)).image fun D => (W₁, I ∪ D)).card ≤
            n.choose (9 - k) := fun I _ =>
          Finset.card_image_le.trans (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.1 hW₁).2, smul_eq_mul]
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [Finset.sum_const, show P9.card = n.choose 9 by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin], smul_eq_mul, mul_assoc]
    have hch_le : n.choose 9 * (9 : ℕ).choose k * n.choose (9 - k) ≤ n ^ (18 - k) := by
      have h9k : (9 : ℕ).choose k ≤ (9 : ℕ).factorial := by
        have hall : ∀ j ≤ 9, (9 : ℕ).choose j ≤ (9 : ℕ).factorial := by decide
        exact hall k hk
      have h1 : n.choose 9 * (9 : ℕ).choose k ≤ n ^ 9 := by
        calc n.choose 9 * (9 : ℕ).choose k ≤ n.choose 9 * (9 : ℕ).factorial := Nat.mul_le_mul_left _ h9k
          _ = n.descFactorial 9 := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ n ^ 9 := Nat.descFactorial_le_pow n 9
      have h2 : n.choose (9 - k) ≤ n ^ (9 - k) := Nat.choose_le_pow n (9 - k)
      calc n.choose 9 * (9 : ℕ).choose k * n.choose (9 - k)
          ≤ n ^ 9 * n ^ (9 - k) := Nat.mul_le_mul h1 h2
        _ = n ^ (9 + (9 - k)) := (pow_add n 9 (9 - k)).symm
        _ = n ^ (18 - k) := by congr 1; omega
    exact_mod_cast hnat.trans hch_le
  -- Combine `k = 0, 1, 3`!
  refine (Finset.sum_le_sum hper_pair).trans ?_
  have hpart_k : Pairs = (Pairs.filter fun p => (p.1 ∩ p.2).card = 0) ∪
      (Pairs.filter fun p => (p.1 ∩ p.2).card = 1) ∪
      (Pairs.filter fun p => (p.1 ∩ p.2).card = 3) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; rcases (Finset.mem_filter.1 hp).2.2 with h0 | h1 | h3 <;> tauto
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd01 : Disjoint (Pairs.filter fun p => (p.1 ∩ p.2).card = 0) (Pairs.filter fun p => (p.1 ∩ p.2).card = 1) := by
    rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hd013 : Disjoint ((Pairs.filter fun p => (p.1 ∩ p.2).card = 0) ∪ (Pairs.filter fun p => (p.1 ∩ p.2).card = 1))
      (Pairs.filter fun p => (p.1 ∩ p.2).card = 3) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [hpart_k, Finset.sum_union hd013, Finset.sum_union hd01]
  have hA : ∑ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 0),
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) ≤
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 := by
    have hconst : ∀ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 0),
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) =
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24 := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc ((Pairs.filter fun p => (p.1 ∩ p.2).card = 0).card : ℝ) * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24)
        ≤ (n : ℝ) ^ 18 * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24) :=
          mul_le_mul_of_nonneg_right (hcount_k 0 (by omega)) (by positivity)
      _ = (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  have hB : ∑ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 1),
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) ≤
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 := by
    have hconst : ∀ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 1),
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) =
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24 := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc ((Pairs.filter fun p => (p.1 ∩ p.2).card = 1).card : ℝ) * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24)
        ≤ (n : ℝ) ^ 17 * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 24) :=
          mul_le_mul_of_nonneg_right (hcount_k 1 (by omega)) (by positivity)
      _ = (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 7 := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hC : ∑ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 3),
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) ≤
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 := by
    have hconst : ∀ p ∈ Pairs.filter (fun p => (p.1 ∩ p.2).card = 3),
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ (24 - if (p.1 ∩ p.2).card = 3 then 1 else 0) =
        (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 23 := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc ((Pairs.filter fun p => (p.1 ∩ p.2).card = 3).card : ℝ) * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 23)
        ≤ (n : ℝ) ^ 15 * ((840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 23) :=
          mul_le_mul_of_nonneg_right (hcount_k 3 (by omega)) (by positivity)
      _ = (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 8 := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hsum3 : (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 +
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 +
      (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 =
      3 * (840 : ℝ) ^ 2 * 2 * Real.exp 1 / (n : ℝ) ^ 6 := by ring
  linarith

/-! ### 2. Regime I tail (`10 ≤ w ≤ n^{1/301}`) -/

theorem regime_I_tail :
    Tendsto (fun n : ℕ =>
      (∑ w ∈ Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3)
      orders (𝓝 0) := by
  obtain ⟨n₀, hunif⟩ := uniform_partial_upper
  -- Show eventually `∑_{w ∈ Icc 10 ⌊n^{1/301}⌋} E[X_w] ≤ n * (2 * e / n^5) = O(n^{-4})`, hence `* n^3 → 0`!
  have hbound : ∀ᶠ n : ℕ in orders,
      (∑ w ∈ Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 ≤
      2 * Real.exp 1 / (n : ℝ) := by
    rw [orders, eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (max n₀ 100)] with n hn hadm
    have hn0 : n₀ ≤ n := le_of_max_le_left hn
    have hn100 : 100 ≤ n := le_of_max_le_right hn
    have hper_w : ∀ w ∈ Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ)) ≤ 2 * Real.exp 1 / (n : ℝ) ^ 5 := by
      intro w hw
      have hw10 : 10 ≤ w := (Finset.mem_Icc.1 hw).1
      have hw_ub : (w : ℝ) ≤ (n : ℝ) ^ (1 / 301 : ℝ) :=
        (Nat.cast_le.2 (Finset.mem_Icc.1 hw).2).trans (Nat.floor_le (by positivity))
      -- If `stsCount w = 0`, then `uExp X_w = 0`!
      rcases Nat.eq_zero_or_pos (stsCount w) with h0 | hpos
      · rw [uExp_subsystemCount]
        have hzero : ∀ W ∈ Finset.univ.powersetCard w,
            uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) = 0 := by
          intro W hW
          have hWcard := (Finset.mem_powersetCard.1 hW).2
          unfold uProb
          rw [card_sts_with_subsystem W hWcard, h0, zero_mul, Nat.cast_zero, zero_div]
        rw [Finset.sum_eq_zero hzero]
        positivity
      · -- Otherwise `w` admits an STS, so `w % 2 = 1` and `6 ∣ w * (w - 1)`, forcing `13 ≤ w`!
        obtain ⟨Sw0⟩ := Fintype.card_pos_iff.1 hpos
        have hw_odd : w % 2 = 1 := by
          have := repCount_sts Sw0 ⟨0, by omega⟩; omega
        have hw_six : 6 ∣ w * (w - 1) := ⟨Sw0.1.card, (card_sts_six Sw0).symm⟩
        have hw13 : 13 ≤ w := by
          by_contra hlt
          have hw11 : w = 11 := by omega
          subst hw11; norm_num at hw_six
        set bw := w * (w - 1) / 6
        have hbw6 : 6 * bw = w * (w - 1) := by
          obtain ⟨q, hq⟩ := hw_six; omega
        have hbw_ge : 2 * w ≤ bw := by
          have h12 : 12 ≤ w - 1 := by omega
          have hmul : 6 * (2 * w) ≤ 6 * bw := by
            rw [hbw6]
            calc 6 * (2 * w) = w * 12 := by ring
              _ ≤ w * (w - 1) := Nat.mul_le_mul_left w h12
          omega
        -- Crude bound `stsCount w ≤ (w^3)^bw`: every STS(w) is a `bw`-subset of `univ.powersetCard 3` (size ≤ w^3)!
        have hsts_ub : (stsCount w : ℝ) ≤ ((w : ℝ) ^ 3) ^ bw := by
          have hnat : stsCount w ≤ (w.choose 3).choose bw := by
            let f : SteinerTripleSystem w → {B : Finset (Finset (Fin w)) // B ∈ ((Finset.univ : Finset (Fin w)).powersetCard 3).powersetCard bw} :=
              fun Sw => ⟨Sw.1, Finset.mem_powersetCard.2 ⟨fun b hb => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Sw.2.1 b hb⟩,
                by have := card_sts_six Sw; omega⟩⟩
            have hf : Function.Injective f := fun A B h =>
              Subtype.ext (by have := congrArg (fun x => x.1) h; exact this)
            calc stsCount w = Fintype.card (SteinerTripleSystem w) := rfl
              _ ≤ Fintype.card {B // B ∈ ((Finset.univ : Finset (Fin w)).powersetCard 3).powersetCard bw} :=
                  Fintype.card_le_of_injective f hf
              _ = (((Finset.univ : Finset (Fin w)).powersetCard 3).powersetCard bw).card := Fintype.card_coe _
              _ = (w.choose 3).choose bw := by
                  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          calc (stsCount w : ℝ) ≤ ((w.choose 3).choose bw : ℝ) := by exact_mod_cast hnat
            _ ≤ ((w.choose 3 : ℝ)) ^ bw := choose_le_pow_real _ _
            _ ≤ ((w : ℝ) ^ 3) ^ bw := pow_le_pow_left₀ (by positivity) (choose_le_pow_real w 3) bw
        -- Apply `hunif` to each `W` and each `Sw : STS(w)`!
        rw [uExp_subsystemCount]
        have hper_W : ∀ W ∈ Finset.univ.powersetCard w,
            uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) ≤
              (stsCount w : ℝ) * (2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1) := by
          intro W hW
          have hWcard := (Finset.mem_powersetCard.1 hW).2
          let eW : Fin w ≃ {x : Fin n // x ∈ W} :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
          rw [uProb_isSubsystem_eq_sum W hWcard eW]
          have hper_Sw : ∀ Sw : SteinerTripleSystem w,
              uProb (fun S : SteinerTripleSystem n => (Sw.1.image fun b => b.image fun i => (eW i).1) ⊆ S.1) ≤
                2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1 := by
            intro Sw
            let Q := Sw.1.image fun b => b.image fun i => (eW i).1
            obtain ⟨hQpart, hQcard6, hQrepW, hQrepOut⟩ := embed_sts_partial W hWcard eW Sw
            have hQcard : Q.card = bw := by change 6 * Q.card = w * (w - 1) at hQcard6; omega
            have hrep : ∀ v : Fin n, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ) := by
              intro v
              by_cases hv : v ∈ W
              · have : 2 * (repCount Q v : ℝ) = (w : ℝ) - 1 := by
                  have h1 := hQrepW v hv
                  have : ((2 * repCount Q v : ℕ) : ℝ) = ((w - 1 : ℕ) : ℝ) := by exact_mod_cast h1
                  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w)] at this; push_cast at this; exact this
                linarith
              · rw [hQrepOut v hv, Nat.cast_zero]; positivity
            have hub := hunif n hn0 hadm Q hQpart hrep
            rw [hQcard] at hub
            refine hub.trans ?_
            have hsum_le : 1 / (n : ℝ) * ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 ≤ 1 := by
              have h1 : ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 ≤ (w : ℝ) ^ 3 := by
                calc ∑ v : Fin n, (repCount Q v : ℝ) ^ 2
                    ≤ ∑ v : Fin n, if v ∈ W then (w : ℝ) ^ 2 else 0 := by
                      refine Finset.sum_le_sum fun v _ => ?_
                      split_ifs with hv
                      · have : repCount Q v ≤ w := by
                          have h := hQrepW v hv; change 2 * repCount Q v = w - 1 at h; omega
                        have : (repCount Q v : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
                        nlinarith
                      · rw [hQrepOut v hv]; norm_num
                  _ = (w : ℝ) * (w : ℝ) ^ 2 := by
                      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hWcard, nsmul_eq_mul]
                  _ = (w : ℝ) ^ 3 := by ring
              have hw3_le_n : (w : ℝ) ^ 3 ≤ (n : ℝ) := by
                calc (w : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 301 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hw_ub 3
                  _ = (n : ℝ) ^ (3 / 301 : ℝ) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
                  _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
                  _ = (n : ℝ) := Real.rpow_one _
              rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
            gcongr
          refine (Finset.sum_le_sum fun Sw _ => hper_Sw Sw).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
        refine (Finset.sum_le_sum hper_W).trans ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        -- Combine: `(n.choose w) * (w^3)^bw * 2 * n^{-bw} * e ≤ 2 * e * n^w * (n^{3/301} / n)^bw ≤ 2 * e / n^5`!
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hbase : (w : ℝ) ^ 3 / (n : ℝ) ≤ (n : ℝ) ^ (-(298 / 301 : ℝ)) := by
          have hw3 : (w : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 / 301 : ℝ) := by
            calc (w : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 301 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hw_ub 3
              _ = (n : ℝ) ^ (3 / 301 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          calc (w : ℝ) ^ 3 / (n : ℝ) ≤ (n : ℝ) ^ (3 / 301 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; gcongr
            _ = (n : ℝ) ^ (3 / 301 - 1 : ℝ) := (Real.rpow_sub hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(298 / 301 : ℝ)) := by norm_num
        have hpow_tot : (n : ℝ) ^ w * ((w : ℝ) ^ 3 / (n : ℝ)) ^ bw ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
          calc (n : ℝ) ^ w * ((w : ℝ) ^ 3 / (n : ℝ)) ^ bw
              ≤ (n : ℝ) ^ (w : ℝ) * ((n : ℝ) ^ (-(298 / 301 : ℝ))) ^ (bw : ℝ) := by
                rw [Real.rpow_natCast, Real.rpow_natCast]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase bw) (by positivity)
            _ = (n : ℝ) ^ ((w : ℝ) - (298 / 301 : ℝ) * (bw : ℝ)) := by
                rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
                refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
                have hbw_r : 2 * (w : ℝ) ≤ (bw : ℝ) := by exact_mod_cast hbw_ge
                have hw_r : (13 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw13
                linarith
        have hrew : (n.choose w : ℝ) * ((stsCount w : ℝ) * (2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1)) ≤
            2 * Real.exp 1 * ((n : ℝ) ^ w * ((w : ℝ) ^ 3 / (n : ℝ)) ^ bw) := by
          have h1 : (n.choose w : ℝ) * (stsCount w : ℝ) ≤ (n : ℝ) ^ w * ((w : ℝ) ^ 3) ^ bw :=
            mul_le_mul (choose_le_pow_real n w) hsts_ub (by positivity) (by positivity)
          calc (n.choose w : ℝ) * ((stsCount w : ℝ) * (2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1))
              = ((n.choose w : ℝ) * (stsCount w : ℝ)) * (2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1) := by ring
            _ ≤ ((n : ℝ) ^ w * ((w : ℝ) ^ 3) ^ bw) * (2 * ((n : ℝ) ^ bw)⁻¹ * Real.exp 1) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 * Real.exp 1 * ((n : ℝ) ^ w * ((w : ℝ) ^ 3 / (n : ℝ)) ^ bw) := by
                rw [div_pow]; ring
        calc _ ≤ 2 * Real.exp 1 * ((n : ℝ) ^ w * ((w : ℝ) ^ 3 / (n : ℝ)) ^ bw) := hrew
          _ ≤ 2 * Real.exp 1 * (n : ℝ) ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_left hpow_tot (by positivity)
          _ = 2 * Real.exp 1 / (n : ℝ) ^ 5 := by
              rw [Real.rpow_neg hn_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hper_w) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊).card ≤ ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ := by
        rw [Nat.card_Icc]; omega
      have h2 : (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)).trans_eq (Real.rpow_one _))
      exact (Nat.cast_le.2 h1).trans h2
    calc ((Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊).card : ℝ) * (2 * Real.exp 1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 3
        ≤ (n : ℝ) * (2 * Real.exp 1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 3 := by gcongr
      _ = 2 * Real.exp 1 / (n : ℝ) := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  have hnonneg : ∀ᶠ n : ℕ in orders,
      0 ≤ (∑ w ∈ Finset.Icc 10 ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 :=
    Eventually.of_forall fun n => mul_nonneg
      (Finset.sum_nonneg fun w _ => by
        unfold uExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)
  have htend0 : Tendsto (fun n : ℕ => 2 * Real.exp 1 / (n : ℝ)) orders (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hnonneg hbound

/-! ### 3. Regime II (`n^{1/301} < w ≤ n^{501/1000}`) directly for `E[X_w]` (Patch P1) -/

theorem regime_II_tail :
    Tendsto (fun n : ℕ =>
      (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3)
      orders (𝓝 0) := by
  obtain ⟨n₀, hunif⟩ := uniform_partial_upper
  -- Need `n` large enough that:
  -- 1. `r := ⌊(1/2) n^{1/301}⌋₊ ≥ 30000` (so `r / 13000 ≥ 2` and `r ≥ (1/3) n^{1/301}`)
  -- 2. `39 * e * n^{2/1000 - 1/301} ≤ n^{-1/1000}` (note `2/1000 - 1/301 = -398/301000 < -1/1000 = -301/301000`!)
  -- 3. `r^2 / n ≤ 1` (since `2/301 < 1`).
  have hr_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 301 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hgap_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (97 / 301000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in orders,
      (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 ≤
      2 / (n : ℝ) := by
    rw [orders, eventually_inf_principal]
    filter_upwards [hr_atTop.eventually_ge_atTop 100000,
      hgap_atTop.eventually_ge_atTop (50 * Real.exp 1),
      eventually_ge_atTop (max n₀ 1000)] with n hr_big hgap_big hn hadm
    have hn0 : n₀ ≤ n := le_of_max_le_left hn
    have hn1000 : 1000 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set r := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 301 : ℝ)⌋₊
    have hr_le : (r : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 301 : ℝ) := Nat.floor_le (by positivity)
    have hr_ge : (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 301 : ℝ) ≤ (r : ℝ) := by
      have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 301 : ℝ))
      linarith
    have hr_ge30k : 30000 ≤ r := by
      have : (30000 : ℝ) ≤ (r : ℝ) := by linarith
      exact_mod_cast this
    have hr2_le_n : (r : ℝ) ^ 2 ≤ (n : ℝ) := by
      calc (r : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 301 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = (n : ℝ) ^ (2 / 301 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hper_w : ∀ w ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ)) ≤ 2 / (n : ℝ) ^ 5 := by
      intro w hw
      have hw_lo_nat : ⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1 ≤ w := (Finset.mem_Icc.1 hw).1
      have hw_lo : (n : ℝ) ^ (1 / 301 : ℝ) < (w : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 301 : ℝ))
        have hcast : ((⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ : ℝ) + 1) ≤ (w : ℝ) := by exact_mod_cast hw_lo_nat
        linarith
      have hw_hi : (w : ℝ) ≤ (n : ℝ) ^ (501 / 1000 : ℝ) :=
        (Nat.cast_le.2 (Finset.mem_Icc.1 hw).2).trans (Nat.floor_le (by positivity))
      have hw7 : 7 ≤ w := by
        have : (7 : ℝ) ≤ (w : ℝ) := by linarith
        exact_mod_cast this
      have hr2w : 2 * r ≤ w - 1 := by
        have h1 : (2 * r : ℝ) ≤ (n : ℝ) ^ (1 / 301 : ℝ) := by linarith
        have h2 : (2 * r : ℝ) < (w : ℝ) := h1.trans_lt hw_lo
        have h3 : 2 * r < w := by exact_mod_cast h2
        omega
      set b₀ := w * r / 12
      have hwr_big : 12 * 11 ≤ w * r := by nlinarith
      have hb0_ge : 1 ≤ b₀ := by omega
      have hb0_r_ge : (w : ℝ) * (r : ℝ) / 13 ≤ (b₀ : ℝ) := by
        have h1 : 12 * b₀ + 11 ≥ w * r := by omega
        have h2 : (13 : ℝ) * (b₀ : ℝ) ≥ (w : ℝ) * (r : ℝ) := by
          have : 12 * b₀ + 11 ≤ 13 * b₀ := by omega
          have hwr : w * r ≤ 13 * b₀ := le_trans (by omega) this
          exact_mod_cast hwr
        linarith
      -- Union bound for `uProb (IsSubsystem · W)` via Lemma 3!
      rw [uExp_subsystemCount]
      have hper_W : ∀ W ∈ Finset.univ.powersetCard w,
          uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) ≤
            ((w.choose 3).choose b₀ : ℝ) * (2 * ((n : ℝ) ^ b₀)⁻¹ * Real.exp (w : ℝ)) := by
        intro W hW
        have hWcard := (Finset.mem_powersetCard.1 hW).2
        let eW : Fin w ≃ {x : Fin n // x ∈ W} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
        let Cand := ((W.powersetCard 3).powersetCard b₀).filter fun Q =>
          PalomarTdHost.IsPartialSTS Q ∧ ∀ v : Fin n, repCount Q v ≤ r
        -- By Lemma 3 (`greedy_subpacking_extraction`), every `S` with subsystem `W` contains some `Q ∈ Cand`!
        have hex_Q : ∀ S : SteinerTripleSystem n, IsSubsystem S.1 W → ∃ Q ∈ Cand, Q ⊆ S.1 := by
          intro S hsub
          let Sw := restrictSubsystem S hsub
          have hW_eq : W.card = w := hWcard
          obtain ⟨Q₀, hQ₀sub, hQ₀card, hQ₀deg⟩ :=
            greedy_subpacking_extraction (by omega : 7 ≤ W.card) Sw r (by omega) (by omega)
          let eW' : {x : Fin n // x ∈ W} ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
          have hinj' : Function.Injective (fun i : Fin W.card => (eW'.symm i).1) :=
            fun i j h => eW'.symm.injective (Subtype.ext h)
          let Q : Finset (Finset (Fin n)) := Q₀.image fun b => b.image fun i => (eW'.symm i).1
          have hQsubS : Q ⊆ S.1 := by
            intro b hb
            rcases Finset.mem_image.1 hb with ⟨b₀', hb₀', rfl⟩
            have hb₀Sw := hQ₀sub hb₀'
            rcases Finset.mem_image.1 hb₀Sw with ⟨b₁, hb₁, rfl⟩
            have hb₁S := (Finset.mem_filter.1 hb₁).1
            have hb₁W := (Finset.mem_filter.1 hb₁).2
            have heq : (Finset.univ.filter fun i : Fin W.card => (eW'.symm i).1 ∈ b₁).image
                (fun i => (eW'.symm i).1) = b₁ := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨eW' ⟨x, hb₁W hx⟩, by simpa using hx, by simp⟩⟩
            rwa [heq]
          have hQpart : PalomarTdHost.IsPartialSTS Q :=
            ⟨fun b hb => S.2.1 b (hQsubS hb), fun b₁ hb₁ b₂ hb₂ hne u v hu₁ hu₂ hv₁ hv₂ => by
              by_contra huv
              exact hne ((S.2.2 u v huv).unique ⟨hQsubS hb₁, hu₁, hv₁⟩ ⟨hQsubS hb₂, hu₂, hv₂⟩)⟩
          have hQcard : Q.card = b₀ := by
            have h1 : Q.card = Q₀.card := Finset.card_image_of_injective _ fun b₁ b₂ h => by
              ext i
              have := Finset.ext_iff.1 h (eW'.symm i).1
              simp only [Finset.mem_image] at this
              exact ⟨fun hi => by rcases this.1 ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [hinj' hji] at hj,
                fun hi => by rcases this.2 ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [hinj' hji] at hj⟩
            rw [h1, hQ₀card, hWcard]
          have hQdeg : ∀ v : Fin n, repCount Q v ≤ r := by
            intro v
            by_cases hv : v ∈ W
            · have hle : repCount Q v ≤ repCount Q₀ (eW' ⟨v, hv⟩) := by
                unfold repCount
                refine Finset.card_le_card_of_injOn (fun b => b.preimage (fun i => (eW'.symm i).1) hinj'.injOn) ?_ ?_
                · intro b hb
                  rw [Finset.mem_coe, Finset.mem_filter] at hb
                  rcases Finset.mem_image.1 hb.1 with ⟨b₀', hb₀', rfl⟩
                  have hpre : (b₀'.image fun i => (eW'.symm i).1).preimage (fun i => (eW'.symm i).1) hinj'.injOn = b₀' := by
                    ext i; simp only [Finset.mem_preimage, Finset.mem_image]
                    exact ⟨fun ⟨j, hj, hji⟩ => hinj' hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
                  rw [Finset.mem_coe, Finset.mem_filter]
                  dsimp only
                  rw [hpre]
                  refine ⟨hb₀', ?_⟩
                  rcases Finset.mem_image.1 hb.2 with ⟨i, hi, hiv⟩
                  have : i = eW' ⟨v, hv⟩ := eW'.symm.injective (Subtype.ext (by simpa using hiv))
                  rwa [← this]
                · intro b₁ hb₁ b₂ hb₂ heq
                  rcases Finset.mem_image.1 (Finset.mem_filter.1 hb₁).1 with ⟨b₁₀, _, rfl⟩
                  rcases Finset.mem_image.1 (Finset.mem_filter.1 hb₂).1 with ⟨b₂₀, _, rfl⟩
                  have hpre : ∀ b₀' : Finset (Fin W.card),
                      (b₀'.image fun i => (eW'.symm i).1).preimage (fun i => (eW'.symm i).1) hinj'.injOn = b₀' := fun b₀' => by
                    ext i; simp only [Finset.mem_preimage, Finset.mem_image]
                    exact ⟨fun ⟨j, hj, hji⟩ => hinj' hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
                  dsimp only at heq
                  rw [hpre, hpre] at heq; rw [heq]
              exact hle.trans (hQ₀deg _)
            · have : repCount Q v = 0 := by
                unfold repCount
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro b hb hvb
                rcases Finset.mem_image.1 hb with ⟨b₀', _, rfl⟩
                rcases Finset.mem_image.1 hvb with ⟨i, _, rfl⟩
                exact hv (eW'.symm i).2
              omega
          refine ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨fun b hb =>
            Finset.mem_powersetCard.2 ⟨fun x hx => by
              rcases Finset.mem_image.1 hb with ⟨b₀', _, rfl⟩
              rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
              exact (eW'.symm i).2,
              hQpart.1 b hb⟩, hQcard⟩, hQpart, hQdeg⟩, hQsubS⟩
        -- Union bound over `Q ∈ Cand`!
        have hub_W : uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) ≤
            ∑ Q ∈ Cand, uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) := by
          unfold uProb
          rw [← Finset.sum_div]
          gcongr
          rw [← Nat.cast_sum]
          norm_cast
          simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine (Finset.card_le_card (s := Finset.univ.filter fun S : SteinerTripleSystem n => IsSubsystem S.1 W)
            (t := Cand.biUnion fun Q => Finset.univ.filter fun S : SteinerTripleSystem n => Q ⊆ S.1)
            fun S hS => ?_).trans Finset.card_biUnion_le
          obtain ⟨Q, hQ, hsub⟩ := hex_Q S (Finset.mem_filter.1 hS).2
          exact Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩⟩
        refine hub_W.trans ?_
        have hper_Q : ∀ Q ∈ Cand, uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) ≤
            2 * ((n : ℝ) ^ b₀)⁻¹ * Real.exp (w : ℝ) := by
          intro Q hQ
          have hQ' := Finset.mem_filter.1 hQ
          have hQcard := (Finset.mem_powersetCard.1 hQ'.1).2
          have hQsubW := (Finset.mem_powersetCard.1 hQ'.1).1
          have hub := hunif n hn0 hadm Q hQ'.2.1 (fun v => (Nat.cast_le.2 (hQ'.2.2 v)).trans hr_le)
          rw [hQcard] at hub
          refine hub.trans ?_
          have hsum_le : 1 / (n : ℝ) * ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 ≤ (w : ℝ) := by
            have h1 : ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 ≤ (w : ℝ) * (r : ℝ) ^ 2 := by
              calc ∑ v : Fin n, (repCount Q v : ℝ) ^ 2
                  ≤ ∑ v : Fin n, if v ∈ W then (r : ℝ) ^ 2 else 0 := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    split_ifs with hv
                    · have : (repCount Q v : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 (hQ'.2.2 v)
                      nlinarith
                    · have : repCount Q v = 0 := by
                        unfold repCount
                        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        intro b hb hvb
                        exact hv ((Finset.mem_powersetCard.1 (hQsubW hb)).1 hvb)
                      rw [this]; norm_num
                _ = (w : ℝ) * (r : ℝ) ^ 2 := by
                    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hWcard, nsmul_eq_mul]
            rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
            calc ∑ v : Fin n, (repCount Q v : ℝ) ^ 2 ≤ (w : ℝ) * (r : ℝ) ^ 2 := h1
              _ ≤ (w : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hr2_le_n (by positivity)
          gcongr
        refine (Finset.sum_le_sum hper_Q).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hCand_le : Cand.card ≤ (w.choose 3).choose b₀ := by
          calc Cand.card ≤ ((W.powersetCard 3).powersetCard b₀).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = (w.choose 3).choose b₀ := by rw [Finset.card_powersetCard, Finset.card_powersetCard, hWcard]
        gcongr
      refine (Finset.sum_le_sum hper_W).trans ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      -- Now bound `(n.choose w) * ((w.choose 3).choose b₀) * 2 * n^{-b₀} * e^w ≤ 2 / n^5`!
      have hbase : Real.exp 1 * (w.choose 3 : ℝ) / ((b₀ : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) := by
        have hw3 : (w.choose 3 : ℝ) ≤ (w : ℝ) ^ 3 := choose_le_pow_real w 3
        calc Real.exp 1 * (w.choose 3 : ℝ) / ((b₀ : ℝ) * (n : ℝ))
            ≤ Real.exp 1 * (w : ℝ) ^ 3 / (((w : ℝ) * (r : ℝ) / 13) * (n : ℝ)) := by
              gcongr
          _ = 13 * Real.exp 1 * (w : ℝ) ^ 2 / ((r : ℝ) * (n : ℝ)) := by
              have : (w : ℝ) ≠ 0 := by positivity
              field_simp
          _ ≤ 13 * Real.exp 1 * ((n : ℝ) ^ (501 / 1000 : ℝ)) ^ 2 /
                (((1 / 3 : ℝ) * (n : ℝ) ^ (1 / 301 : ℝ)) * (n : ℝ)) := by
              gcongr
          _ = 39 * Real.exp 1 * (n : ℝ) ^ (-(398 / 301000 : ℝ)) := by
              have h1 : ((n : ℝ) ^ (501 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (1002 / 1000 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
              rw [h1]
              have hden : (n : ℝ) ^ (1 / 301 : ℝ) * (n : ℝ) = (n : ℝ) ^ (302 / 301 : ℝ) := by
                conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; norm_num
              have hdiv : (n : ℝ) ^ (1002 / 1000 : ℝ) / (n : ℝ) ^ (302 / 301 : ℝ) =
                  (n : ℝ) ^ (-(398 / 301000 : ℝ)) := by
                rw [← Real.rpow_sub hn_pos]; norm_num
              calc 13 * Real.exp 1 * (n : ℝ) ^ (1002 / 1000 : ℝ) / (1 / 3 * (n : ℝ) ^ (1 / 301 : ℝ) * (n : ℝ))
                  = 39 * Real.exp 1 * ((n : ℝ) ^ (1002 / 1000 : ℝ) / ((n : ℝ) ^ (1 / 301 : ℝ) * (n : ℝ))) := by ring
                _ = 39 * Real.exp 1 * (n : ℝ) ^ (-(398 / 301000 : ℝ)) := by rw [hden, hdiv]
          _ ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) := by
              have hsplit : (n : ℝ) ^ (-(398 / 301000 : ℝ)) =
                  (n : ℝ) ^ (-(97 / 301000 : ℝ)) * (n : ℝ) ^ (-(1 / 1000 : ℝ)) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              rw [hsplit, ← mul_assoc]
              have hle1 : 39 * Real.exp 1 * (n : ℝ) ^ (-(97 / 301000 : ℝ)) ≤ 1 := by
                rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
                have := Real.exp_pos 1
                linarith
              nlinarith [Real.rpow_pos_of_pos hn_pos (-(1 / 1000 : ℝ))]
      have hch_b0 : ((w.choose 3).choose b₀ : ℝ) * ((n : ℝ) ^ b₀)⁻¹ ≤
          ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ b₀ := by
        calc ((w.choose 3).choose b₀ : ℝ) * ((n : ℝ) ^ b₀)⁻¹
            ≤ (Real.exp 1 * (w.choose 3 : ℝ) / (b₀ : ℝ)) ^ b₀ * ((n : ℝ) ^ b₀)⁻¹ :=
              mul_le_mul_of_nonneg_right (choose_le_exp_div_pow _ _ hb0_ge) (by positivity)
          _ = (Real.exp 1 * (w.choose 3 : ℝ) / ((b₀ : ℝ) * (n : ℝ))) ^ b₀ := by
              rw [← inv_pow, ← mul_pow]; congr 1; ring
          _ ≤ ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ b₀ := pow_le_pow_left₀ (by positivity) hbase b₀
      have hexp_le_n : Real.exp (w : ℝ) ≤ (n : ℝ) ^ w := by
        have he_le : Real.exp 1 ≤ (n : ℝ) := by
          have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
          linarith [Real.exp_one_lt_d9]
        calc Real.exp (w : ℝ) = (Real.exp 1) ^ w := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ (n : ℝ) ^ w := pow_le_pow_left₀ (Real.exp_pos 1).le he_le w
      have htot : (n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ b₀ * (n : ℝ) ^ w ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
        calc (n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ b₀ * (n : ℝ) ^ w
            = (n : ℝ) ^ (2 * (w : ℝ) - (b₀ : ℝ) / 1000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
                ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 1; ring
          _ ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
              have hr30k : (30000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge30k
              have hw7r : (7 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw7
              have hb0_ge2 : (w : ℝ) * 2300 ≤ (b₀ : ℝ) := by nlinarith
              linarith
      calc (n.choose w : ℝ) * (((w.choose 3).choose b₀ : ℝ) * (2 * ((n : ℝ) ^ b₀)⁻¹ * Real.exp (w : ℝ)))
          = 2 * ((n.choose w : ℝ) * (((w.choose 3).choose b₀ : ℝ) * ((n : ℝ) ^ b₀)⁻¹) * Real.exp (w : ℝ)) := by ring
        _ ≤ 2 * ((n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ b₀ * (n : ℝ) ^ w) := by
            gcongr
            exact choose_le_pow_real n w
        _ ≤ 2 * (n : ℝ) ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_left htot (by norm_num)
        _ = 2 / (n : ℝ) ^ 5 := by
            rw [Real.rpow_neg hn_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hper_w) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊).card ≤
          ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
      have h2 : (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)).trans_eq (Real.rpow_one _))
      exact (Nat.cast_le.2 h1).trans h2
    calc _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 5) * (n : ℝ) ^ 3 := by gcongr
      _ = 2 / (n : ℝ) := by field_simp
  have hnonneg : ∀ᶠ n : ℕ in orders,
      0 ≤ (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 301 : ℝ)⌋₊ + 1) ⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊,
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 :=
    Eventually.of_forall fun n => mul_nonneg
      (Finset.sum_nonneg fun w _ => by
        unfold uExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)
  have htend0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) orders (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hnonneg hbound

/-! ### 4. Regime III (`n^{501/1000} < w ≤ (n - 1) / 2`) via Theorem 2 -/

/-- Exact edge codegrees in `⊤ : SimpleGraph (Fin w)` and `completeMinus W`. -/
lemma edgeCodegree_top {w : ℕ} (e : Sym2 (Fin w)) (he : e ∈ (⊤ : SimpleGraph (Fin w)).edgeFinset) :
    edgeCodegree (⊤ : SimpleGraph (Fin w)) e = w - 2 := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := SimpleGraph.mem_edgeFinset.1 he
  unfold edgeCodegree
  trans (({u, v} : Finset (Fin w))ᶜ).card
  · congr 1; ext z; simp [Sym2.mem_iff, ne_comm]
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair huv]

lemma edgeCodegree_completeMinus_cross {n w : ℕ} {W : Finset (Fin n)} (hW : W.card = w)
    {u v : Fin n} (hu : u ∈ W) (hv : v ∉ W) :
    codegree (completeMinus W) u v = n - w - 1 := by
  unfold codegree
  have hset : (Finset.univ.filter fun z : Fin n => (completeMinus W).Adj u z ∧ (completeMinus W).Adj v z) =
      (Wᶜ).erase v := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_compl]
    change ((u ≠ z ∧ ¬(u ∈ W ∧ z ∈ W)) ∧ (v ≠ z ∧ ¬(v ∈ W ∧ z ∈ W))) ↔ z ≠ v ∧ z ∉ W
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨hvz, _⟩⟩
      exact ⟨hvz.symm, fun hzW => h1 ⟨hu, hzW⟩⟩
    · rintro ⟨hzv, hzW⟩
      exact ⟨⟨fun h => hzW (h ▸ hu), fun ⟨_, h⟩ => hzW h⟩, ⟨hzv.symm, fun ⟨h, _⟩ => hv h⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_compl.2 hv), Finset.card_compl, Fintype.card_fin, hW]

lemma edgeCodegree_completeMinus_bulk {n w : ℕ} {W : Finset (Fin n)} (_hW : W.card = w)
    {u v : Fin n} (hu : u ∉ W) (hv : v ∉ W) (huv : u ≠ v) :
    codegree (completeMinus W) u v = n - 2 := by
  unfold codegree
  have hset : (Finset.univ.filter fun z : Fin n => (completeMinus W).Adj u z ∧ (completeMinus W).Adj v z) =
      ({u, v} : Finset (Fin n))ᶜ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    change ((u ≠ z ∧ ¬(u ∈ W ∧ z ∈ W)) ∧ (v ≠ z ∧ ¬(v ∈ W ∧ z ∈ W))) ↔ z ≠ u ∧ z ≠ v
    exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨Ne.symm h1, Ne.symm h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨Ne.symm h1, fun ⟨h, _⟩ => hu h⟩, ⟨Ne.symm h2, fun ⟨h, _⟩ => hv h⟩⟩⟩
  rw [hset, Finset.card_compl, Fintype.card_fin, Finset.card_pair huv]

set_option maxHeartbeats 400000 in
theorem regime_III_tail :
    Tendsto (fun n : ℕ =>
      (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2),
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3)
      orders (𝓝 0) := by
  -- From `StsV4.Main.main_thm_1_1_log`: eventually `log S_n ≥ n(n-1)/6 * (log n - 2)`.
  have hSn_lb : ∀ᶠ n : ℕ in orders, (n : ℝ) * ((n : ℝ) - 1) / 6 * (Real.log (n : ℝ) - 2) ≤ Real.log (stsCount n : ℝ) := by
    have hlog := Metric.tendsto_nhds.1 StsV4.Main.main_thm_1_1_log (1 / 10) (by norm_num)
    rw [orders_eq_stsV4]
    filter_upwards [hlog, (eventually_ge_atTop 10).filter_mono inf_le_left] with n hn hn10
    rw [Real.dist_eq, sub_zero] at hn
    rw [stsCount_eq_stsV4]
    have hlow := (abs_lt.1 hn).1
    unfold PalomarStsV4.mainStsLog at hlow
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog32 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hnr : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith
  -- Eventually `1000 * n * (log n)^2 ≤ (1 / 48) * n^{1002 / 1000}` and `10 * log n ≤ (1 / 48) * n^{1002 / 1000}`!
  have hdom : ∀ᶠ n : ℕ in atTop,
      1000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 10 * Real.log (n : ℝ) ≤
        (1 / 48 : ℝ) * (n : ℝ) ^ (1002 / 1000 : ℝ) := by
    have h1 := eventually_log_sq_le_rpow (α := 2 / 1000) (C := 50000) (by norm_num)
    filter_upwards [h1, eventually_ge_atTop 100] with n hn hn100
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    have hmul : (n : ℝ) * (50000 * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) * (n : ℝ) ^ (2 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hn hn_pos.le
    have hpow : (n : ℝ) * (n : ℝ) ^ (2 / 1000 : ℝ) = (n : ℝ) ^ (1002 / 1000 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hpow] at hmul
    have hnr : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    nlinarith
  have hbound : ∀ᶠ n : ℕ in orders,
      (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2),
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 ≤
      1 / (n : ℝ) := by
    filter_upwards [hSn_lb, hdom.filter_mono inf_le_left,
      (eventually_ge_atTop 1000).filter_mono inf_le_left,
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)] with n hSn hdom_n hn1000 hadm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hSn_pos : (0 : ℝ) < (stsCount n : ℝ) := by exact_mod_cast stsCount_pos_of_admissible hadm
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := by
        have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    have hper_w : ∀ w ∈ Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2),
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ)) ≤ 1 / (n : ℝ) ^ 5 := by
      intro w hw
      have hw_lo_nat := (Finset.mem_Icc.1 hw).1
      have hw_hi_nat := (Finset.mem_Icc.1 hw).2
      have hw_lo : (n : ℝ) ^ (501 / 1000 : ℝ) < (w : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (501 / 1000 : ℝ))
        have hcast : ((⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ : ℝ) + 1) ≤ (w : ℝ) := by exact_mod_cast hw_lo_nat
        linarith
      have hw_ge20 : 20 ≤ w := by
        have h1 : (20 : ℝ) ≤ (n : ℝ) ^ (501 / 1000 : ℝ) := by
          have : (20 : ℝ) ^ 2 ≤ (n : ℝ) := by
            have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
            linarith
          calc (20 : ℝ) = ((20 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
            _ ≤ (n : ℝ) ^ (501 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        have : (20 : ℝ) ≤ (w : ℝ) := by linarith
        exact_mod_cast this
      have h2w : 2 * w + 1 ≤ n := by omega
      rw [uExp_subsystemCount]
      have hper_W : ∀ W ∈ Finset.univ.powersetCard w,
          uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) ≤
            1 / ((n.choose w : ℝ) * (n : ℝ) ^ 5) := by
        intro W hW
        have hWcard := (Finset.mem_powersetCard.1 hW).2
        unfold uProb
        rw [card_sts_with_subsystem W hWcard, Nat.cast_mul]
        -- If `stsCount w = 0` or `tdCount (completeMinus W) = 0`, LHS = 0!
        rcases Nat.eq_zero_or_pos (stsCount w) with h0 | hSw_pos
        · rw [h0, Nat.cast_zero, zero_mul, zero_div]; positivity
        rcases Nat.eq_zero_or_pos (tdCount (completeMinus W)) with h0 | hTD_pos
        · rw [h0, Nat.cast_zero, mul_zero, zero_div]; positivity
        have hch_pos : (0 : ℝ) < (n.choose w : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : w ≤ n)
        -- Apply Theorem 2 (`universal_entropy_bound`) to `⊤ : SimpleGraph (Fin w)` and `completeMinus W`!
        have hub_Sw : Real.log (stsCount w : ℝ) ≤
            (w : ℝ) * ((w : ℝ) - 1) / 6 * (Real.log (w : ℝ) - 2) + 120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          have htd_w : 1 ≤ tdCount (⊤ : SimpleGraph (Fin w)) := by
            have heq : tdCount (⊤ : SimpleGraph (Fin w)) = stsCount w :=
              Fintype.card_congr
                { toFun := fun S => ⟨S.1, S.2.1, S.2.2.2⟩
                  invFun := fun S => ⟨S.1, S.2.1, fun _ _ _ _ _ _ hne => hne, S.2.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            omega
          have h1 := universal_entropy_bound (⊤ : SimpleGraph (Fin w)) htd_w
          have heq_td : tdCount (⊤ : SimpleGraph (Fin w)) = stsCount w :=
            Fintype.card_congr
              { toFun := fun S => ⟨S.1, S.2.1, S.2.2.2⟩
                invFun := fun S => ⟨S.1, S.2.1, fun _ _ _ _ _ _ hne => hne, S.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [heq_td] at h1
          have hsum_e : ∑ e ∈ (⊤ : SimpleGraph (Fin w)).edgeFinset, discreteJ w (edgeCodegree (⊤ : SimpleGraph (Fin w)) e) =
              ((w.choose 2 : ℕ) : ℝ) * discreteJ w (w - 2) := by
            rw [Finset.sum_congr rfl fun e he => by rw [edgeCodegree_top e he], Finset.sum_const, nsmul_eq_mul]
            congr 1
            exact_mod_cast (by
              rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
          have h1' : Real.log (stsCount w : ℝ) ≤ ((w.choose 2 : ℕ) : ℝ) * discreteJ w (w - 2) := by
            refine h1.trans (le_of_eq ?_)
            convert hsum_e
          have hJ := discreteJ_le_closed (n := w) (c := w - 2) (by omega) (by omega) (by omega)
          have hw2_cast : ((w - 2 : ℕ) : ℝ) = (w : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ w)]; norm_num
          have hch2 : (w.choose 2 : ℝ) = (w : ℝ) * ((w : ℝ) - 1) / 2 := by
            rw [Nat.choose_two_right]; have : 2 ∣ w * (w - 1) := Nat.even_mul_pred_self w |>.two_dvd
            obtain ⟨q, hq⟩ := this; rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
            have hq_r : (2 : ℝ) * (q : ℝ) = (w : ℝ) * ((w : ℝ) - 1) := by
              have : ((2 * q : ℕ) : ℝ) = ((w * (w - 1) : ℕ) : ℝ) := by exact_mod_cast hq.symm
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w)] at this; push_cast at this; exact this
            linarith
          have hlog_w : Real.log ((w - 2 : ℕ) : ℝ) ≤ Real.log (w : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < w - 2)) (by exact_mod_cast Nat.sub_le w 2)
          have hlog_wn : Real.log (w : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : w ≤ n))
          have hfrac_w : (w : ℝ) * ((w : ℝ) - 1) / 2 * (120 * (Real.log (w : ℝ)) ^ 2 / ((w - 2 : ℕ) : ℝ)) ≤
              120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            rw [hw2_cast]
            have hwr : (20 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge20
            have hrat : ((w : ℝ) - 1) / (2 * ((w : ℝ) - 2)) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            have hsq : (Real.log (w : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))) hlog_wn 2
            calc (w : ℝ) * ((w : ℝ) - 1) / 2 * (120 * (Real.log (w : ℝ)) ^ 2 / ((w : ℝ) - 2))
                = 120 * (w : ℝ) * (((w : ℝ) - 1) / (2 * ((w : ℝ) - 2))) * (Real.log (w : ℝ)) ^ 2 := by
                  have : (w : ℝ) - 2 ≠ 0 := by linarith
                  field_simp
              _ ≤ 120 * (w : ℝ) * 1 * (Real.log (n : ℝ)) ^ 2 := by gcongr
              _ = 120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
          calc Real.log (stsCount w : ℝ)
              ≤ (w : ℝ) * ((w : ℝ) - 1) / 2 *
                  ((Real.log ((w - 2 : ℕ) : ℝ) - 2) / 3 + 120 * (Real.log (w : ℝ)) ^ 2 / ((w - 2 : ℕ) : ℝ)) := by
                rw [← hch2]; exact h1'.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
            _ ≤ (w : ℝ) * ((w : ℝ) - 1) / 6 * (Real.log (w : ℝ) - 2) + 120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
                have hmain_le : (w : ℝ) * ((w : ℝ) - 1) / 2 * ((Real.log ((w - 2 : ℕ) : ℝ) - 2) / 3) ≤
                    (w : ℝ) * ((w : ℝ) - 1) / 6 * (Real.log (w : ℝ) - 2) := by
                  have hnn : 0 ≤ (w : ℝ) * ((w : ℝ) - 1) / 6 := by
                    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
                    nlinarith
                  nlinarith
                linarith
        -- Apply Theorem 2 to `completeMinus W`: partition edges into cross (`w(n-w)`) and bulk (`(n-w).choose 2`)!
        have hub_TD : Real.log (tdCount (completeMinus W) : ℝ) ≤
            (w : ℝ) * ((n : ℝ) - (w : ℝ)) / 3 * (Real.log (n : ℝ) - 2) +
            ((n : ℝ) - (w : ℝ)) * ((n : ℝ) - (w : ℝ) - 1) / 6 * (Real.log (n : ℝ) - 2) +
            400 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          have h1 := universal_entropy_bound (completeMinus W) hTD_pos
          -- Every edge `e ∈ (completeMinus W).edgeFinset` has codegree either `n - w - 1` (cross) or `n - 2` (bulk)!
          -- In BOTH cases `n - w - 1 ≥ n / 2 - 1 ≥ n / 3` and `c ≤ n`, so `discreteJ n c ≤ (log n - 2) / 3 + 360 * (log n)^2 / n`!
          -- WAIT A SECOND!! CHECK THAT!!
          -- We don't even need the `log(1 - w/n)` term in Lean 4!! Just bound `log c ≤ log n` AND `c ≥ n / 3` for EVERY edge of `completeMinus W`!!
          have hedge_ub : ∀ e ∈ (completeMinus W).edgeFinset,
              discreteJ n (edgeCodegree (completeMinus W) e) ≤
                (Real.log (n : ℝ) - 2) / 3 + 360 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            have hadj : (completeMinus W).Adj u v := SimpleGraph.mem_edgeFinset.1 he
            have hedge_eq : edgeCodegree (completeMinus W) s(u, v) = codegree (completeMinus W) u v := by
              unfold edgeCodegree codegree; congr 1; ext z; simp [Sym2.mem_iff]
            have hc_ge : n / 3 ≤ edgeCodegree (completeMinus W) s(u, v) := by
              rw [hedge_eq]
              by_cases hu : u ∈ W
              · have hv : v ∉ W := fun h => hadj.2 ⟨hu, h⟩
                rw [edgeCodegree_completeMinus_cross hWcard hu hv]; omega
              · by_cases hv : v ∈ W
                · have hsym : codegree (completeMinus W) u v = codegree (completeMinus W) v u := by
                    unfold codegree; congr 1; ext z; simp [and_comm]
                  rw [hsym, edgeCodegree_completeMinus_cross hWcard hv hu]; omega
                · rw [edgeCodegree_completeMinus_bulk hWcard hu hv hadj.1]; omega
            have hc_le : edgeCodegree (completeMinus W) s(u, v) ≤ n := by
              rw [hedge_eq]
              unfold codegree
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            have hJ := discreteJ_le_closed (n := n) (c := edgeCodegree (completeMinus W) s(u, v))
              (by omega) (by omega) hc_le
            refine hJ.trans ?_
            have hlog_le : Real.log (edgeCodegree (completeMinus W) s(u, v) : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < edgeCodegree (completeMinus W) s(u, v)))
                (by exact_mod_cast hc_le)
            have hc_r : (n : ℝ) / 3 ≤ (edgeCodegree (completeMinus W) s(u, v) : ℝ) := by
              have : (n / 3 : ℕ) ≤ edgeCodegree (completeMinus W) s(u, v) := hc_ge
              have hdiv : (n : ℝ) / 3 ≤ ((n / 3 : ℕ) : ℝ) + 1 := by
                have hlt := Nat.lt_mul_div_succ n (by norm_num : 0 < 3)
                have : (n : ℝ) < 3 * ((n / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hlt
                linarith
              -- Actually `n - w - 1 ≥ (n - 1) / 2 ≥ n / 3 + 1` for `n ≥ 1000`!
              have hc_ge' : n / 3 + 1 ≤ edgeCodegree (completeMinus W) s(u, v) := by
                rw [hedge_eq]
                by_cases hu : u ∈ W
                · have hv : v ∉ W := fun h => hadj.2 ⟨hu, h⟩
                  rw [edgeCodegree_completeMinus_cross hWcard hu hv]; omega
                · by_cases hv : v ∈ W
                  · have hsym : codegree (completeMinus W) u v = codegree (completeMinus W) v u := by
                      unfold codegree; congr 1; ext z; simp [and_comm]
                    rw [hsym, edgeCodegree_completeMinus_cross hWcard hv hu]; omega
                  · rw [edgeCodegree_completeMinus_bulk hWcard hu hv hadj.1]; omega
              have : ((n / 3 : ℕ) : ℝ) + 1 ≤ (edgeCodegree (completeMinus W) s(u, v) : ℝ) := by exact_mod_cast hc_ge'
              linarith
            have hfrac : 120 * (Real.log (n : ℝ)) ^ 2 / (edgeCodegree (completeMinus W) s(u, v) : ℝ) ≤
                360 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
              calc 120 * (Real.log (n : ℝ)) ^ 2 / (edgeCodegree (completeMinus W) s(u, v) : ℝ)
                  ≤ 120 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) / 3) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hc_r
                _ = 360 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by ring
            linarith
          -- Count `|(completeMinus W).edgeFinset| = n.choose 2 - w.choose 2`!
          have hedge_card : ((completeMinus W).edgeFinset.card : ℝ) =
              (w : ℝ) * ((n : ℝ) - (w : ℝ)) + ((n : ℝ) - (w : ℝ)) * ((n : ℝ) - (w : ℝ) - 1) / 2 := by
            have hdisj : Disjoint (completeMinus W).edgeFinset ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter
                fun e => Sym2.lift ⟨fun u v => u ∈ W ∧ v ∈ W, fun _ _ => propext and_comm⟩ e) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              induction e using Sym2.ind with | _ u v =>
              exact (SimpleGraph.mem_edgeFinset.1 h1).2 (Finset.mem_filter.1 h2).2
            have hunion : (completeMinus W).edgeFinset ∪ ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter
                fun e => Sym2.lift ⟨fun u v => u ∈ W ∧ v ∈ W, fun _ _ => propext and_comm⟩ e) =
                (⊤ : SimpleGraph (Fin n)).edgeFinset := by
              ext e; induction e using Sym2.ind with | _ u v =>
              simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk]
              change (u ≠ v ∧ ¬(u ∈ W ∧ v ∈ W)) ∨ (u ≠ v ∧ (u ∈ W ∧ v ∈ W)) ↔ u ≠ v
              tauto
            have hW_edges : (((⊤ : SimpleGraph (Fin n)).edgeFinset.filter
                fun e => Sym2.lift ⟨fun u v => u ∈ W ∧ v ∈ W, fun _ _ => propext and_comm⟩ e)).card = w.choose 2 := by
              rw [← hWcard, ← Finset.card_powersetCard 2 W]
              refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
              · intro e he
                induction e using Sym2.ind with | _ u v =>
                have h1 := Finset.mem_filter.1 he
                have huv : u ≠ v := SimpleGraph.mem_edgeFinset.1 h1.1
                refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
                · simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
                  rcases hx with rfl | rfl; exact h1.2.1; exact h1.2.2
                · have hto : (s(u, v) : Sym2 (Fin n)).toFinset = {u, v} := by
                    ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
                  rw [hto, Finset.card_pair huv]
              · intro e₁ _ e₂ _ h
                induction e₁ using Sym2.ind with | _ u₁ v₁ =>
                induction e₂ using Sym2.ind with | _ u₂ v₂ =>
                have heq := Finset.ext_iff.1 h
                simp only [Sym2.mem_toFinset, Sym2.mem_iff] at heq
                rw [Sym2.eq_iff]
                rcases (heq u₁).1 (Or.inl rfl) with rfl | rfl
                · rcases (heq v₁).1 (Or.inr rfl) with rfl | rfl
                  · rcases (heq v₂).2 (Or.inr rfl) with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
                · rcases (heq v₁).1 (Or.inr rfl) with rfl | rfl
                  · exact Or.inr ⟨rfl, rfl⟩
                  · rcases (heq u₂).2 (Or.inl rfl) with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
              · intro s hs
                obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
                have hsub := (Finset.mem_powersetCard.1 hs).1
                refine ⟨s(u, v), Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 huv,
                  hsub (Finset.mem_insert_self u _), hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩, ?_⟩
                ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hunion, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hW_edges] at hsum
            have hdiff_nat : ((completeMinus W).edgeFinset.card : ℝ) = (n.choose 2 : ℝ) - (w.choose 2 : ℝ) := by
              have : (completeMinus W).edgeFinset.card + w.choose 2 = n.choose 2 := hsum.symm
              have : ((completeMinus W).edgeFinset.card : ℝ) + (w.choose 2 : ℝ) = (n.choose 2 : ℝ) := by exact_mod_cast this
              linarith
            have hch2_fn : ∀ m : ℕ, 1 ≤ m → (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m hm => by
              rw [Nat.choose_two_right]
              obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self m).two_dvd
              rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
              have : (2 : ℝ) * (q : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
                have h1 : ((2 * q : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hq.symm
                rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm] at h1; push_cast at h1; exact h1
              linarith
            rw [hdiff_nat, hch2_fn n (by omega), hch2_fn w (by omega)]
            ring
          refine h1.trans ((Finset.sum_le_sum hedge_ub).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, hedge_card]
          have hcard_le : (w : ℝ) * ((n : ℝ) - (w : ℝ)) + ((n : ℝ) - (w : ℝ)) * ((n : ℝ) - (w : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
            have hwr : (0 : ℝ) ≤ (w : ℝ) := by positivity
            have hwn : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w ≤ n)
            nlinarith
          have herr : ((w : ℝ) * ((n : ℝ) - (w : ℝ)) + ((n : ℝ) - (w : ℝ)) * ((n : ℝ) - (w : ℝ) - 1) / 2) *
              (360 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ≤ 400 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            calc _ ≤ ((n : ℝ) ^ 2 / 2) * (360 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 180 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by field_simp; ring
              _ ≤ 400 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.log (n : ℝ))]
          linarith
        -- Now take logs of `uProb * n.choose w` and crush!
        rw [le_div_iff₀ (by positivity)]
        have hpos_lhs : 0 < (stsCount w : ℝ) * (tdCount (completeMinus W) : ℝ) / (stsCount n : ℝ) *
            ((n.choose w : ℝ) * (n : ℝ) ^ 5) := by positivity
        rw [← Real.exp_log hpos_lhs, ← Real.exp_zero]
        apply Real.exp_le_exp.2
        have hlog_expand :
            Real.log ((stsCount w : ℝ) * (tdCount (completeMinus W) : ℝ) / (stsCount n : ℝ) *
              ((n.choose w : ℝ) * (n : ℝ) ^ 5)) =
            Real.log (stsCount w : ℝ) + Real.log (tdCount (completeMinus W) : ℝ) - Real.log (stsCount n : ℝ) +
              Real.log (n.choose w : ℝ) + 5 * Real.log (n : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hSn_pos.ne',
            Real.log_mul (by exact_mod_cast hSw_pos.ne') (by exact_mod_cast hTD_pos.ne'),
            Real.log_mul hch_pos.ne' (by positivity), Real.log_pow]
          norm_num; ring
        rw [hlog_expand]
        have hlog_ch : Real.log (n.choose w : ℝ) ≤ (w : ℝ) * Real.log (n : ℝ) := by
          have := Real.log_le_log hch_pos (choose_le_pow_real n w)
          rwa [Real.log_pow] at this
        -- Exact cancellation of all `(log n - 2)` terms!
        have hcancel :
            (w : ℝ) * ((w : ℝ) - 1) / 6 * (Real.log (w : ℝ) - 2) +
            (w : ℝ) * ((n : ℝ) - (w : ℝ)) / 3 * (Real.log (n : ℝ) - 2) +
            ((n : ℝ) - (w : ℝ)) * ((n : ℝ) - (w : ℝ) - 1) / 6 * (Real.log (n : ℝ) - 2) -
            (n : ℝ) * ((n : ℝ) - 1) / 6 * (Real.log (n : ℝ) - 2) =
            (w : ℝ) * ((w : ℝ) - 1) / 6 * Real.log ((w : ℝ) / (n : ℝ)) := by
          rw [Real.log_div (by positivity) hn_pos.ne']
          ring
        have hlog_wn : Real.log ((w : ℝ) / (n : ℝ)) ≤ -(1 / 2 : ℝ) := by
          have hhalf : (w : ℝ) / (n : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hn_pos]
            have : (2 * w : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * w ≤ n)
            linarith
          have h1 := Real.log_le_log (by positivity) hhalf
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
          linarith [Real.log_two_gt_d9]
        have hneg : (w : ℝ) * ((w : ℝ) - 1) / 6 * Real.log ((w : ℝ) / (n : ℝ)) ≤
            -(1 / 24 : ℝ) * (n : ℝ) ^ (1002 / 1000 : ℝ) := by
          have hw_sq : (n : ℝ) ^ (1002 / 1000 : ℝ) ≤ (w : ℝ) ^ 2 := by
            calc (n : ℝ) ^ (1002 / 1000 : ℝ) = ((n : ℝ) ^ (501 / 1000 : ℝ)) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
              _ ≤ (w : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hw_lo.le 2
          have hww1 : (w : ℝ) ^ 2 / 2 ≤ (w : ℝ) * ((w : ℝ) - 1) := by
            have : (20 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge20
            nlinarith
          have hww2 : (n : ℝ) ^ (1002 / 1000 : ℝ) / 12 ≤ (w : ℝ) * ((w : ℝ) - 1) / 6 := by linarith
          nlinarith
        have hwr_le : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w ≤ n)
        have hrem : 120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 + 400 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 +
            (w : ℝ) * Real.log (n : ℝ) + 5 * Real.log (n : ℝ) ≤
            1000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 10 * Real.log (n : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
          have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_left hlogn_ge1 hlog_nn
          have h1 : (w : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul hwr_le hlog_le_sq hlog_nn hn_pos.le
          have h2 : 120 * (w : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 120 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr_le (by norm_num : (0 : ℝ) ≤ 120))
              (sq_nonneg (Real.log (n : ℝ)))
            exact this
          have h3 : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
          linarith
        have hpow_pos := Real.rpow_pos_of_pos hn_pos (1002 / 1000 : ℝ)
        linarith
      refine (Finset.sum_le_sum hper_W).trans ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hch_ne : (n.choose w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : w ≤ n)).ne'
      field_simp; rfl
    refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hper_w) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2)).card : ℝ) ≤ (n : ℝ) := by
      have : (Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2)).card ≤ n := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 3 := by gcongr
      _ = 1 / (n : ℝ) := by field_simp
  have hnonneg : ∀ᶠ n : ℕ in orders,
      0 ≤ (∑ w ∈ Finset.Icc (⌊(n : ℝ) ^ (501 / 1000 : ℝ)⌋₊ + 1) ((n - 1) / 2),
        uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ))) * (n : ℝ) ^ 3 :=
    Eventually.of_forall fun n => mul_nonneg
      (Finset.sum_nonneg fun w _ => by
        unfold uExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)
  have htend0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) orders (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hnonneg hbound

end StsSubsystems.Regimes

end
