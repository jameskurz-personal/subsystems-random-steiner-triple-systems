module

public import StsSubsystems.PalomarDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discrete concavity of `a_d = log(d!) / (2 d)` and explicit upper bounds on `discreteJ`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves without any Gamma function or continuous integration:
1. Strict discrete concavity `discreteA (d + 1) - 2 * discreteA d + discreteA (d - 1) ≤ 0` for all `d ≥ 2`.
2. Supporting-line Jensen inequality: for every `d₀ ≥ 1` and `d ≥ 1`,
   `discreteA d ≤ discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((d : ℝ) - d₀)`.
3. Monotonicity `discreteA d ≤ discreteA (d + 1)` for `d ≥ 1`, and `piecewiseA t ≤ discreteA (⌊t⌋₊ + 1)`.
4. Zero-integral factorial upper bound `log(d!) ≤ (d + 1) log(d + 1) - d` for all `d ≥ 1`.
5. Explicit closed-form upper bound on `discreteJ n c`:
   `discreteJ n c ≤ (log c - 2) / 3 + 40 * (log (n + 2)) ^ 2 / c` for all `6 ≤ n` and `2 ≤ c ≤ n`.
-/

@[expose] public section

namespace StsSubsystems.DiscreteConcavity

open Finset Real PalomarStsSubsystems

/-! ### Elementary logarithm inequalities -/

lemma log_one_add_ge_div {x : ℝ} (hx : 0 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 / (1 + x) := by positivity
  have h := Real.log_le_sub_one_of_pos h2
  rw [Real.log_div one_ne_zero h1.ne', Real.log_one, zero_sub] at h
  have h3 : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
  linarith

lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

/-! ### Zero-integral factorial upper bound and discrete concavity -/

/-- Elementary zero-integral bound: `log(d!) ≤ (d + 1) log(d + 1) - d` for all `d ≥ 1`. -/
theorem log_factorial_le (d : ℕ) (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1) * Real.log ((d : ℝ) + 1) - (d : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    norm_num at *
    linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Real.log ((k : ℝ) + 1) ≤
        (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) - ((k : ℝ) + 1)) -
        (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - (k : ℝ)) := by
      have hdiv : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by field_simp; ring
      have hlog : 1 / ((k : ℝ) + 2) ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
        rw [hdiv]
        have h := log_one_add_ge_div (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        refine le_trans ?_ h
        have eq1 : (1 / ((k : ℝ) + 1)) / (1 + 1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 2) := by
          field_simp; ring
        linarith
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hmul : (1 : ℝ) ≤ ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
        have eq2 : ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) = 1 := by field_simp
        linarith
      linarith
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have eqk : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [eqk]
    linarith

/-- Helper: `2 d log d - 2 log(d!) ≥ d - 1` for all `d ≥ 2`. -/
lemma two_d_log_d_sub_two_log_fact_ge (d : ℕ) (hd : 2 ≤ d) :
    (d : ℝ) - 1 ≤ 2 * (d : ℝ) * Real.log (d : ℝ) - 2 * Real.log (d.factorial : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac]
    norm_num
    linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hdiv : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
    have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      rw [hdiv]
      have h := log_one_add_ge_div (by positivity : (0 : ℝ) < 1 / (k : ℝ))
      refine le_trans ?_ h
      have eq1 : (1 / (k : ℝ)) / (1 + 1 / (k : ℝ)) = 1 / ((k : ℝ) + 1) := by field_simp
      linarith
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hinc : (1 : ℝ) ≤ 2 * (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      have h2 : (1 : ℝ) ≤ 2 * (k : ℝ) * (1 / ((k : ℝ) + 1)) := by
        rw [mul_one_div, one_le_div (by positivity)]; linarith
      linarith
    rw [hfac, Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith

/-- Discrete concavity of `discreteA`: `a_{d+1} - a_d ≤ a_d - a_{d-1}` for all `d ≥ 2`. -/
theorem discreteA_concave (d : ℕ) (hd : 2 ≤ d) :
    discreteA (d + 1) - discreteA d ≤ discreteA d - discreteA (d - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d + 1 ≠ 0 := by omega
  have hdm1 : d - 1 ≠ 0 := by omega
  simp only [discreteA, hd0, hd1, hdm1, ↓reduceIte]
  have hr : (0 : ℝ) < (d : ℝ) := by positivity
  have hr1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hrm1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcast_m1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hcast_p1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hcast_m1, hcast_p1]
  have hfac_p1 : Real.log (((d + 1).factorial : ℕ) : ℝ) =
      Real.log (d.factorial : ℝ) + Real.log ((d : ℝ) + 1) := by
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hfac_m1 : Real.log (((d - 1).factorial : ℕ) : ℝ) =
      Real.log (d.factorial : ℝ) - Real.log (d : ℝ) := by
    have hmul : (d.factorial : ℝ) = (d : ℝ) * (((d - 1).factorial : ℕ) : ℝ) := by
      have : d.factorial = d * (d - 1).factorial := (Nat.mul_factorial_pred hd0).symm
      exact_mod_cast this
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hfac_p1, hfac_m1]
  have hdenom : (0 : ℝ) < 2 * ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) := by positivity
  rw [← sub_nonpos]
  have halg :
      (Real.log (d.factorial : ℝ) + Real.log ((d : ℝ) + 1)) / (2 * ((d : ℝ) + 1)) -
        Real.log (d.factorial : ℝ) / (2 * (d : ℝ)) -
      (Real.log (d.factorial : ℝ) / (2 * (d : ℝ)) -
        (Real.log (d.factorial : ℝ) - Real.log (d : ℝ)) / (2 * ((d : ℝ) - 1))) =
      (2 * Real.log (d.factorial : ℝ) - 2 * (d : ℝ) * Real.log (d : ℝ) +
        (d : ℝ) * ((d : ℝ) - 1) * (Real.log ((d : ℝ) + 1) - Real.log (d : ℝ))) /
        (2 * ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1)) := by
    field_simp; ring
  rw [halg, div_nonpos_iff]
  right
  refine ⟨?_, hdenom.le⟩
  have hlog : Real.log ((d : ℝ) + 1) - Real.log (d : ℝ) ≤ 1 / (d : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hdiv : ((d : ℝ) + 1) / (d : ℝ) = 1 + 1 / (d : ℝ) := by field_simp
    rw [hdiv]
    exact log_one_add_le (by positivity)
  have hmul : (d : ℝ) * ((d : ℝ) - 1) * (Real.log ((d : ℝ) + 1) - Real.log (d : ℝ)) ≤ (d : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1))
    have eq1 : (d : ℝ) * ((d : ℝ) - 1) * (1 / (d : ℝ)) = (d : ℝ) - 1 := by field_simp
    linarith
  have hge := two_d_log_d_sub_two_log_fact_ge d hd
  linarith

/-- First differences of `discreteA` are antitone on `ℕ_{\ge 1}`. -/
lemma discreteA_diff_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    discreteA (n + 1) - discreteA n ≤ discreteA (m + 1) - discreteA m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have h2 : 2 ≤ k + 1 := by omega
    have hc := discreteA_concave (k + 1) h2
    simp only [Nat.add_sub_cancel] at hc
    exact hc.trans ih

/-- Supporting-line inequality for `discreteA`: for all `d₀ ≥ 1` and `d ≥ 1`,
`discreteA d ≤ discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * (d - d₀)`. -/
theorem discreteA_supporting_line {d₀ d : ℕ} (hd₀ : 1 ≤ d₀) (hd : 1 ≤ d) :
    discreteA d ≤ discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((d : ℝ) - (d₀ : ℝ)) := by
  rcases le_total d₀ d with h | h
  · induction d, h using Nat.le_induction with
    | base => simp
    | succ k hdk ih =>
      have hk : discreteA (k + 1) - discreteA k ≤ discreteA (d₀ + 1) - discreteA d₀ :=
        discreteA_diff_anti hd₀ hdk
      have ih' := ih (by omega)
      push_cast
      linarith
  · induction d₀, h using Nat.le_induction with
    | base => simp
    | succ k hdk ih =>
      have hdiff : discreteA (k + 2) - discreteA (k + 1) ≤ discreteA (k + 1) - discreteA k :=
        discreteA_diff_anti (by omega) (by omega)
      have hdk_r : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
      have ih' := ih (by omega)
      have hstep : (discreteA (k + 1) - discreteA k) * ((d : ℝ) - (k : ℝ)) ≤
          (discreteA (k + 2) - discreteA (k + 1)) * ((d : ℝ) - (k : ℝ)) := by
        nlinarith
      push_cast
      linarith

/-- `discreteA` is non-decreasing on `ℕ_{\ge 1}`. -/
lemma discreteA_mono_succ (d : ℕ) (hd : 1 ≤ d) : discreteA d ≤ discreteA (d + 1) := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d + 1 ≠ 0 := by omega
  simp only [discreteA, hd0, hd1, ↓reduceIte]
  have hfac : Real.log (((d + 1).factorial : ℕ) : ℝ) =
      Real.log (d.factorial : ℝ) + Real.log ((d : ℝ) + 1) := by
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  rw [hfac]
  have hbound : Real.log (d.factorial : ℝ) ≤ (d : ℝ) * Real.log ((d : ℝ) + 1) := by
    have hpow : (d.factorial : ℝ) ≤ ((d : ℝ) + 1) ^ d := by
      have hnat : d.factorial ≤ (d + 1) ^ d := by
        calc d.factorial ≤ d ^ d := Nat.factorial_le_pow d
          _ ≤ (d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ d) d
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

lemma discreteA_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : discreteA m ≤ discreteA n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (discreteA_mono_succ k (hm.trans hmk))

/-- Discrete Jensen inequality for any finite weighted average with total weight `W > 0`. -/
theorem discreteA_jensen {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hf : ∀ i ∈ s, 1 ≤ f i) :
    (∑ i ∈ s, w i * discreteA (f i)) / (∑ i ∈ s, w i) ≤
      piecewiseA ((∑ i ∈ s, w i * (f i : ℝ)) / (∑ i ∈ s, w i)) := by
  set W := ∑ i ∈ s, w i
  set μ := (∑ i ∈ s, w i * (f i : ℝ)) / W
  have hμ1 : 1 ≤ μ := by
    rw [le_div_iff₀ hW, one_mul]
    calc W = ∑ i ∈ s, w i * 1 := by simp [W]
      _ ≤ ∑ i ∈ s, w i * (f i : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hfi : (1 : ℝ) ≤ (f i : ℝ) := by exact_mod_cast hf i hi
        exact mul_le_mul_of_nonneg_left hfi (hw i hi)
  set d₀ := max 1 ⌊μ⌋₊
  have hd₀ : 1 ≤ d₀ := le_max_left _ _
  have hsum : ∑ i ∈ s, w i * discreteA (f i) ≤
      ∑ i ∈ s, w i * (discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((f i : ℝ) - (d₀ : ℝ))) :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (discreteA_supporting_line hd₀ (hf i hi)) (hw i hi)
  have hlin :
      ∑ i ∈ s, w i * (discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((f i : ℝ) - (d₀ : ℝ))) =
      W * discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((∑ i ∈ s, w i * (f i : ℝ)) - W * (d₀ : ℝ)) := by
    have hrewrite : ∀ i ∈ s,
        w i * (discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * ((f i : ℝ) - (d₀ : ℝ))) =
        w i * discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * (w i * (f i : ℝ)) -
          w i * ((discreteA (d₀ + 1) - discreteA d₀) * (d₀ : ℝ)) := fun i _ => by ring
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hlin] at hsum
  rw [div_le_iff₀ hW]
  unfold piecewiseA
  dsimp only
  have hμ_eq : ∑ i ∈ s, w i * (f i : ℝ) = W * μ := by
    rw [mul_comm]; exact (div_eq_iff hW.ne').1 rfl
  rw [hμ_eq] at hsum
  have hmul : (discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * (μ - (d₀ : ℝ))) * W =
      W * discreteA d₀ + (discreteA (d₀ + 1) - discreteA d₀) * (W * μ - W * (d₀ : ℝ)) := by ring
  linarith

/-- For `t ≥ 1`, `piecewiseA t ≤ discreteA (⌊t⌋₊ + 1)`. -/
lemma piecewiseA_le_succ {t : ℝ} (ht : 1 ≤ t) :
    piecewiseA t ≤ discreteA (⌊t⌋₊ + 1) := by
  unfold piecewiseA
  have h1 : 1 ≤ ⌊t⌋₊ := Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 ht).ne'
  rw [max_eq_right h1]
  have hdiff : 0 ≤ discreteA (⌊t⌋₊ + 1) - discreteA ⌊t⌋₊ :=
    sub_nonneg.2 (discreteA_mono_succ ⌊t⌋₊ h1)
  have hlt : t - (⌊t⌋₊ : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one t
    linarith
  nlinarith

/-- For `t ≥ 1`, `2 * piecewiseA t ≤ log(t + 2) - 1 + log(t + 2) / t`. -/
theorem two_piecewiseA_le {t : ℝ} (ht : 1 ≤ t) :
    2 * piecewiseA t ≤ Real.log (t + 2) - 1 + Real.log (t + 2) / t := by
  have h1 := piecewiseA_le_succ ht
  set d := ⌊t⌋₊ + 1
  have hd : 2 ≤ d := by
    have : 1 ≤ ⌊t⌋₊ := Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 ht).ne'
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge_t : t ≤ (d : ℝ) := by
    push_cast [d]; exact (Nat.lt_floor_add_one t).le
  have hd_le_t1 : (d : ℝ) ≤ t + 1 := by
    have : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    push_cast [d]; linarith
  have ha : 2 * discreteA d = Real.log (d.factorial : ℝ) / (d : ℝ) := by
    unfold discreteA
    simp only [show d ≠ 0 by omega, ↓reduceIte]
    field_simp
  have hfac := log_factorial_le d (by omega)
  have hdiv : Real.log (d.factorial : ℝ) / (d : ℝ) ≤
      Real.log ((d : ℝ) + 1) - 1 + Real.log ((d : ℝ) + 1) / (d : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have eq1 : (Real.log ((d : ℝ) + 1) - 1 + Real.log ((d : ℝ) + 1) / (d : ℝ)) * (d : ℝ) =
        ((d : ℝ) + 1) * Real.log ((d : ℝ) + 1) - (d : ℝ) := by field_simp; ring
    linarith
  have hlog_mono : Real.log ((d : ℝ) + 1) ≤ Real.log (t + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hfrac : Real.log ((d : ℝ) + 1) / (d : ℝ) ≤ Real.log (t + 2) / t := by
    calc Real.log ((d : ℝ) + 1) / (d : ℝ) ≤ Real.log (t + 2) / (d : ℝ) := by gcongr
      _ ≤ Real.log (t + 2) / t := div_le_div_of_nonneg_left hlog_nonneg (by linarith) hd_ge_t
  linarith

/-! ### Finite-sum identities and closed-form upper bound on `discreteJ n c` -/

lemma three_mul_sum_k_mul_pred (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, (k * (k - 1) : ℕ) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | _ | m'
    · simp
    · simp
    · have h1 : m' + 2 - 1 = m' + 1 := by omega
      have h2 : m' + 2 - 2 = m' := by omega
      have h3 : m' + 3 - 1 = m' + 2 := by omega
      have h4 : m' + 3 - 2 = m' + 1 := by omega
      change (m' + 2) * (m' + 2 - 1) * (m' + 2 - 2) + 3 * ((m' + 2) * (m' + 2 - 1)) =
        (m' + 3) * (m' + 3 - 1) * (m' + 3 - 2)
      rw [h1, h2, h3, h4]
      ring

lemma sum_permWeight {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range n, permWeight n k = 1 / 3 := by
  unfold permWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hsum : (∑ k ∈ Finset.range n, ((k * (k - 1) : ℕ) : ℝ)) =
      ((n * (n - 1) * (n - 2) : ℕ) : ℝ) / 3 := by
    rw [← Nat.cast_sum]
    have h3 : (3 : ℝ) * ((∑ k ∈ Finset.range n, k * (k - 1) : ℕ) : ℝ) =
        ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast three_mul_sum_k_mul_pred n
    linarith
  rw [hsum]
  have hden : (0 : ℝ) < ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) * (n - 2) := by
      have : 0 < n := by omega
      have : 0 < n - 1 := by omega
      have : 0 < n - 2 := by omega
      positivity
    exact_mod_cast this
  field_simp

lemma permProb3_le_cube {n k : ℕ} (hn : 6 ≤ n) (hk : k < n) :
    permProb3 n k ≤ ((k : ℝ) / ((n : ℝ) - 1)) ^ 3 := by
  unfold permProb3
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases lt_or_ge k 5 with hk5 | hk5
  · have hzero : (k - 2) * (k - 3) * (k - 4) = 0 := by
      have : k - 4 = 0 := by omega
      rw [this, mul_zero]
    rw [hzero, Nat.cast_zero, zero_div]
    positivity
  · have hden_pos : (0 : ℝ) < (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ) := by
      have : 0 < (n - 3) * (n - 4) * (n - 5) := by
        have : 0 < n - 3 := by omega
        have : 0 < n - 4 := by omega
        have : 0 < n - 5 := by omega
        positivity
      exact_mod_cast this
    have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : ((k - 2 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) ≤ (k : ℝ) / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 3)) hn1]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; nlinarith
    have h2 : ((k - 3 : ℕ) : ℝ) / ((n - 4 : ℕ) : ℝ) ≤ (k : ℝ) / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 4)) hn1]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; nlinarith
    have h3 : ((k - 4 : ℕ) : ℝ) / ((n - 5 : ℕ) : ℝ) ≤ (k : ℝ) / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 5)) hn1]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; nlinarith
    push_cast
    have eq1 : (((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) * ((k - 4 : ℕ) : ℝ)) /
        (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ)) =
        (((k - 2 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ)) *
        ((((k - 3 : ℕ) : ℝ) / ((n - 4 : ℕ) : ℝ)) *
        (((k - 4 : ℕ) : ℝ) / ((n - 5 : ℕ) : ℝ))) := by ring
    rw [eq1, pow_three]
    exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)

lemma permWeight_le_sq {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) :
    permWeight n k ≤ ((k : ℝ) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
  unfold permWeight
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hz : k * (k - 1) = 0 := by
      rcases k with _ | _ | _ <;> simp_all
    rw [hz, Nat.cast_zero, zero_div]
    positivity
  · have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden : (0 : ℝ) < ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    have hkn : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
    -- Need k*(k-1)*n*(n-1)^2 ≤ k^2 * n * (n-1) * (n-2), i.e., (k-1)*(n-1) ≤ k*(n-2) <=> k + 1 ≤ n!
    have hcore : ((k : ℝ) - 1) * ((n : ℝ) - 1) ≤ (k : ℝ) * ((n : ℝ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) * ((n : ℝ) - 1))
    linarith

/-- Harmonic sum bound: `∑_{k=1}^{m} 1 / k ≤ log(m) + 1` for `m ≥ 1`. -/
lemma harmonic_le_log_self (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hstep : 1 / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hdiv : ((j : ℝ) + 1) / (j : ℝ) = 1 + 1 / (j : ℝ) := by field_simp
      rw [hdiv]
      have h := log_one_add_ge_div (by positivity : (0 : ℝ) < 1 / (j : ℝ))
      refine le_trans ?_ h
      have eq1 : (1 / (j : ℝ)) / (1 + 1 / (j : ℝ)) = 1 / ((j : ℝ) + 1) := by field_simp
      linarith
    push_cast
    linarith

/-- Harmonic sum bound: `∑_{k=1}^{m} 1 / k ≤ log(m + 1) + 1`. -/
lemma harmonic_le_log (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log ((m : ℝ) + 1) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · refine (harmonic_le_log_self m hm).trans ?_
    have := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ)) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    linarith

/-- Lower bound on the discrete cube-log sum:
`∑_{k=1}^{n-1} k^2 log((n-1)/k) ≥ (n-1)^3 / 9 - (n-1)^2 log(n-1)`?
Actually even simpler via the exact elementary inequality:
for `k ∈ {1, ..., m}`, `∑_{k=1}^{m} (k^3 - (k-1)^3) log(m/k) = ∑_{k=1}^{m-1} k^3 log((k+1)/k)`! -/
lemma sum_cube_diff_log_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) * Real.log ((m : ℝ) / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ))) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htop : Real.log (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) = 0 := by
      rw [div_self (by positivity), Real.log_one]
    rw [htop, mul_zero, zero_add]
    have hlog_split : ∀ k ∈ Finset.Icc 1 j,
        Real.log (((j + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log ((j : ℝ) / (k : ℝ)) + Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
      intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      push_cast
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    rw [Finset.sum_congr rfl fun k hk => by rw [hlog_split k hk, mul_add]]
    rw [Finset.sum_add_distrib, ih, ← Finset.sum_mul]
    have htelesc : ∑ k ∈ Finset.Icc 1 j, ((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) = (j : ℝ) ^ 3 := by
      clear ih hlog_split hsplit htop
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ihr]
        push_cast; ring
    rw [htelesc]
    have hsplit2 : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.add_sub_cancel]
    rw [hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

/-- Sum of squares `∑_{k=1}^{m-1} k^2 ≥ (m - 1)^3 / 3`. -/
lemma sum_sq_ge_cube_div_three (r : ℕ) :
    ((r : ℝ) ^ 3) / 3 ≤ ∑ k ∈ Finset.Icc 1 r, (k : ℝ) ^ 2 := by
  induction r with
  | zero => simp
  | succ j ih =>
    rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    push_cast
    have hcube : ((j : ℝ) + 1) ^ 3 / 3 = (j : ℝ) ^ 3 / 3 + (j : ℝ) ^ 2 + (j : ℝ) + 1 / 3 := by ring
    have hsq : ((j : ℝ) + 1) ^ 2 = (j : ℝ) ^ 2 + 2 * (j : ℝ) + 1 := by ring
    linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Key discrete log-integral bound:
`∑_{k=2}^{n-1} permWeight n k * (3 * log(k / (n - 1))) ≤ -1/3 + 12 * log n / n` for `n ≥ 6`. -/
lemma sum_permWeight_three_log_le {n : ℕ} (hn : 6 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * (3 * Real.log ((k : ℝ) / ((n : ℝ) - 1))) ≤
      -(1 : ℝ) / 3 + 12 * Real.log (n : ℝ) / (n : ℝ) := by
  set m := n - 1
  have hm : 5 ≤ m := by omega
  have hm_r : (m : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) * (n - 2) := by
      have : 0 < n - 1 := by omega
      have : 0 < n - 2 := by omega
      positivity
    exact_mod_cast this
  -- Rewrite log(k / m) = -log(m / k) and bound k(k-1) from below in terms of k^3 - (k-1)^3 = 3k^2 - 3k + 1!
  -- Notice 3 * k * (k - 1) = (k^3 - (k-1)^3) - 1!! EXACT IDENTITY!!
  have h_id : ∀ k ∈ Finset.Icc 2 m,
      permWeight n k * (3 * Real.log ((k : ℝ) / ((n : ℝ) - 1))) =
      -(((((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) - 1) * Real.log ((m : ℝ) / (k : ℝ))) /
        ((n * (n - 1) * (n - 2) : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    unfold permWeight
    rw [← hm_r]
    have hlog_neg : Real.log ((k : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (k : ℝ)) := by
      rw [Real.log_div hk_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hk_pos.ne']; ring
    rw [hlog_neg]
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl h_id, Finset.sum_neg_distrib]
  have hsum_div_const : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ),
      ∑ i ∈ s, f i / c = (∑ i ∈ s, f i) / c := fun s f c => by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  rw [hsum_div_const]
  -- Now lower bound S := ∑_{k=2}^m ((k^3 - (k-1)^3 - 1) * log(m/k))!
  -- First, adding k = 1 adds (1 - 1) * log m = 0! So the sum over Icc 2 m equals the sum over Icc 1 m!
  have h_add1 :
      ∑ k ∈ Finset.Icc 2 m, (((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3 - 1) * Real.log ((m : ℝ) / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3 - 1) * Real.log ((m : ℝ) / (k : ℝ))) := by
    have hs : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
    norm_num
  rw [h_add1]
  have hsplit :
      ∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3 - 1) * Real.log ((m : ℝ) / (k : ℝ))) =
      (∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) * Real.log ((m : ℝ) / (k : ℝ)))) -
      (∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, sum_cube_diff_log_eq m (by omega)]
  -- Lower bound first sum: k^3 * log((k+1)/k) ≥ k^3 / (k + 1) ≥ k^2 - k!
  have hfirst : ((m - 1 : ℕ) : ℝ) ^ 3 / 3 - ((m : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ))) := by
    have hterm : ∀ k ∈ Finset.Icc 1 (m - 1),
        (k : ℝ) ^ 2 - (k : ℝ) ≤ (k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      have hdiv : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [hdiv]
        have h := log_one_add_ge_div (by positivity : (0 : ℝ) < 1 / (k : ℝ))
        refine le_trans ?_ h
        have eq1 : (1 / (k : ℝ)) / (1 + 1 / (k : ℝ)) = 1 / ((k : ℝ) + 1) := by field_simp
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
      refine le_trans ?_ hmul
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum1
    have hsq := sum_sq_ge_cube_div_three (m - 1)
    have hlin : ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) ≤ (m : ℝ) ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ)
          ≤ ∑ _k ∈ Finset.Icc 1 (m - 1), (m : ℝ) := Finset.sum_le_sum fun k hk => by
            have := (Finset.mem_Icc.1 hk).2; exact_mod_cast (by omega : k ≤ m)
        _ = ((m - 1 : ℕ) : ℝ) * (m : ℝ) := by simp
        _ ≤ (m : ℝ) * (m : ℝ) := by
            have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            nlinarith
        _ = (m : ℝ) ^ 2 := by ring
    linarith
  -- Upper bound second sum: ∑_{k=1}^m log(m/k) ≤ m * log m ≤ n * log n
  have hsecond : ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ))
        ≤ ∑ _k ∈ Finset.Icc 1 m, Real.log (n : ℝ) := Finset.sum_le_sum fun k hk => by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ (by linarith)]
          have : (m : ℝ) ≤ (n : ℝ) := by linarith
          nlinarith
      _ = (m : ℝ) * Real.log (n : ℝ) := by simp
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := by
          have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          nlinarith
  -- Combine and compare with n(n-1)(n-2)/3!
  have hD : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hm1_r : ((m - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), hm_r]; push_cast; ring
  have hlogn : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hnr : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Need: - (S / D) ≤ -1/3 + 12 log n / n, i.e., D / 3 - S ≤ 12 (log n) * D / n
  rw [neg_div, ← sub_nonneg]
  have hgoal : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) / 3 -
      ((((n : ℝ) - 2) ^ 3) / 3 - ((n : ℝ) - 1) ^ 2 - (n : ℝ) * Real.log (n : ℝ)) ≤
      12 * Real.log (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    -- LHS = ((n-2)/3) * (n(n-1) - (n-2)^2) + (n-1)^2 + n log n
    --     = ((n-2)/3) * (3n - 4) + (n-1)^2 + n log n ≤ 2 n^2 + n log n ≤ 3 n^2 log n
    -- RHS = 12 * log n * (n-1)(n-2) ≥ 12 * log n * (n^2 / 2) = 6 n^2 log n!
    have hquad : (n : ℝ) ^ 2 / 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
    nlinarith
  have hD_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have hS_ge : (((n : ℝ) - 2) ^ 3) / 3 - ((n : ℝ) - 1) ^ 2 - (n : ℝ) * Real.log (n : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ))) -
      ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ)) := by
    rw [hm1_r, hm_r] at hfirst
    linarith
  rw [hD]
  have hrhs_eq : -(1 / 3 : ℝ) + 12 * Real.log (n : ℝ) / (n : ℝ) -
      -(((∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ))) -
        ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ))) /
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) =
      (((∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) ^ 3 * Real.log (((k : ℝ) + 1) / (k : ℝ))) -
        ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / (k : ℝ))) -
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 +
        12 * Real.log (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2))) /
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hrhs_eq]
  exact div_nonneg (by linarith) hD_pos.le

/-- **Closed-form upper bound on `discreteJ n c`**:
For all `n ≥ 6` and `2 ≤ c ≤ n`,
`discreteJ n c ≤ (log c - 2) / 3 + 120 * (log n)^2 / c`. -/
theorem discreteJ_le_closed {n c : ℕ} (hn : 6 ≤ n) (hc2 : 2 ≤ c) (hcn : c ≤ n) :
    discreteJ n c ≤ (Real.log (c : ℝ) - 2) / 3 + 120 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
  unfold discreteJ
  simp only [show ¬c ≤ 1 by omega, ↓reduceIte]
  have hn_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hcn_r : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hlogc_pos : (0 : ℝ) < Real.log (c : ℝ) := Real.log_pos (by linarith)
  have hlogc_le : Real.log (c : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hcn_r
  -- Step 1: apply two_piecewiseA_le to each term
  have hstep1 :
      ∑ k ∈ Finset.range n, permWeight n k * (2 * piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) ≤
      ∑ k ∈ Finset.range n, permWeight n k *
        (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) - 1 +
         Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hw_nn : 0 ≤ permWeight n k := by unfold permWeight; positivity
    have ht1 : 1 ≤ 1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k := by
      unfold permProb3; linarith [show 0 ≤ ((c - 1 : ℕ) : ℝ) *
        ((((k - 2) * (k - 3) * (k - 4) : ℕ) : ℝ) / (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ)) by positivity]
    exact mul_le_mul_of_nonneg_left (two_piecewiseA_le ht1) hw_nn
  -- Note: k = 0, 1 have permWeight = 0, so restrict to Icc 2 (n - 1)!
  have hrestrict : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.range n, permWeight n k * f k =
      ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * f k := by
    intro f
    have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : permWeight n 0 = 0 := by unfold permWeight; simp
    have h1 : permWeight n 1 = 0 := by unfold permWeight; simp
    rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add]
  -- For each k ∈ Icc 2 (n - 1), bound the integrand:
  -- Let x_k = (k / (n - 1))^3. Then 1 + (c - 1) permProb3 n k + 2 ≤ 3 + c * x_k.
  -- Claim A: log(3 + c * x_k) ≤ log c + 3 * log(k / (n - 1)) + 4 * (log n) / (c * x_k)!
  --   Case 1: c * x_k ≥ 1 -> log(3 + c * x_k) = log(c * x_k) + log(1 + 3/(c * x_k)) ≤ log(c * x_k) + 3 / (c * x_k).
  --   Case 2: c * x_k < 1 -> log(3 + c * x_k) ≤ log 4 ≤ 2, while -log(c * x_k) = log(1 / (c * x_k)) ≤ 1 / (c * x_k) (since log u ≤ u)!
  --     So log(3 + c * x_k) - log(c * x_k) ≤ 2 + 1 / (c * x_k) ≤ 3 / (c * x_k) (since 1 / (c * x_k) > 1)!
  --   WAIT A SECOND!! In BOTH cases, log(3 + c * x_k) ≤ log(c * x_k) + 3 / (c * x_k)!!
  --   CHECK THAT!!
  --   Case 1 (y ≥ 1): log(3 + y) - log y = log(1 + 3/y) ≤ 3/y!
  --   Case 2 (0 < y < 1): log(3 + y) - log y = log(3/y + 1) ≤ 3/y (using log(1 + u) ≤ u)!!
  --   IT HOLDS FOR ALL y > 0 IN ONE SINGLE LINE: log(3 + y) - log y = log(1 + 3/y) ≤ 3/y!!
  have hclaimA : ∀ k ∈ Finset.Icc 2 (n - 1),
      Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) ≤
      Real.log (c : ℝ) + 3 * Real.log ((k : ℝ) / ((n : ℝ) - 1)) +
        3 / ((c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkn : k < n := by have := (Finset.mem_Icc.1 hk).2; omega
    have hx_pos : 0 < ((k : ℝ) / ((n : ℝ) - 1)) ^ 3 := by
      have : (0 : ℝ) < (k : ℝ) := by positivity
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    set y := (c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3
    have hy_pos : 0 < y := by positivity
    have hle : 1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2 ≤ 3 + y := by
      have hp := permProb3_le_cube hn hkn
      have hc1 : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
      have hnn : 0 ≤ permProb3 n k := by unfold permProb3; positivity
      have h1 : ((c - 1 : ℕ) : ℝ) * permProb3 n k ≤ (c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3 :=
        mul_le_mul hc1 hp hnn (by positivity)
      linarith
    have hlog1 : Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) ≤ Real.log (3 + y) :=
      Real.log_le_log (by
        have hnn : 0 ≤ ((c - 1 : ℕ) : ℝ) * permProb3 n k := by unfold permProb3; positivity
        linarith) hle
    have hlog2 : Real.log (3 + y) = Real.log y + Real.log (1 + 3 / y) := by
      rw [← Real.log_mul hy_pos.ne' (by positivity)]
      congr 1; field_simp; ring
    have hlog3 : Real.log (1 + 3 / y) ≤ 3 / y := log_one_add_le (by positivity)
    have hlogy : Real.log y = Real.log (c : ℝ) + 3 * Real.log ((k : ℝ) / ((n : ℝ) - 1)) := by
      rw [Real.log_mul (by positivity) hx_pos.ne', Real.log_pow]
      norm_num
    linarith
  -- Claim B: bound permWeight n k * (3 / (c * x_k)) ≤ 3 / (c * k) for k ∈ Icc 2 (n - 1)!
  have hclaimB : ∀ k ∈ Finset.Icc 2 (n - 1),
      permWeight n k * (3 / ((c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3)) ≤ 3 / ((c : ℝ) * (k : ℝ)) := by
    intro k hk
    have hkn : k < n := by have := (Finset.mem_Icc.1 hk).2; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have := (Finset.mem_Icc.1 hk).1; positivity
    have hw := permWeight_le_sq (by omega) hkn
    have hpos : 0 ≤ 3 / ((c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3) := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    calc permWeight n k * (3 / ((c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3))
        ≤ ((k : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) * (3 / ((c : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 3)) :=
          mul_le_mul_of_nonneg_right hw hpos
      _ = (((n : ℝ) - 1) / (n : ℝ)) * (3 / ((c : ℝ) * (k : ℝ))) := by
          have : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp
      _ ≤ 1 * (3 / ((c : ℝ) * (k : ℝ))) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = 3 / ((c : ℝ) * (k : ℝ)) := one_mul _
  -- Claim C: bound ∑_{k=2}^{n-1} permWeight n k * (log(3 + (c-1)permProb3 n k) / (1 + (c-1)permProb3 n k))!
  -- Notice numerator ≤ log(c + 2) ≤ 2 * log n (since c + 2 ≤ n + 2 ≤ n^2 for n ≥ 6).
  -- For k ≤ 7: permWeight n k ≤ 7 * 6 / (n(n-1)(n-2)) ≤ 42 / (n * (n/2) * (n/2)) = 168 / n^3,
  --   Wait: simpler! For k ≤ 7, there are 6 terms (k=2..7), each permWeight ≤ 49 / (n * (n-1)^2),
  --   actually even simpler: 1 / (1 + (c - 1) permProb3 n k) ≤ 1 for k ≤ 7,
  --   and for k ≥ 8: (k - 2) ≥ k / 2, (k - 3) ≥ k / 2, (k - 4) ≥ k / 2!
  --   So permProb3 n k ≥ (k / 2)^3 / n^3 = k^3 / (8 n^3), and c - 1 ≥ c / 2,
  --   so 1 + (c - 1) permProb3 n k ≥ (c / 2) * (k^3 / (8 n^3)) = c k^3 / (16 n^3)!
  --   Then permWeight n k / (1 + (c - 1) permProb3 n k)
  --     ≤ (k^2 / (n (n - 1)^2)) * (16 n^3 / (c k^3))
  --     = 16 * (n / (n - 1))^2 / (c * k) ≤ 16 * (6/5)^2 / (c * k) ≤ 24 / (c * k)!!
  have hlog_num : ∀ k ∈ Finset.Icc 2 (n - 1),
      Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) ≤ 2 * Real.log (n : ℝ) := by
    intro k hk
    have hkn : k < n := by have := (Finset.mem_Icc.1 hk).2; omega
    have hp1 : permProb3 n k ≤ 1 := by
      refine (permProb3_le_cube hn hkn).trans ?_
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (k : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hn1_pos]
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      exact pow_le_one₀ (by positivity) this
    have hle : 1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2 ≤ (n : ℝ) ^ 2 := by
      have hc1 : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
      have h1 : ((c - 1 : ℕ) : ℝ) * permProb3 n k ≤ (c : ℝ) * 1 :=
        mul_le_mul hc1 hp1 (by unfold permProb3; positivity) (by positivity)
      nlinarith
    have hlog := Real.log_le_log (by
      have : 0 ≤ ((c - 1 : ℕ) : ℝ) * permProb3 n k := by unfold permProb3; positivity
      linarith) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hclaimC_sum :
      ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k *
        (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) ≤
      100 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        permWeight n k *
          (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) ≤
        if k ≤ 7 then
          (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))
        else
          (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))) := by
      intro k hk
      have hkn : k < n := by have := (Finset.mem_Icc.1 hk).2; omega
      have hnum := hlog_num k hk
      have hw_nn : 0 ≤ permWeight n k := by unfold permWeight; positivity
      have hden1 : 1 ≤ 1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k := by
        have : 0 ≤ ((c - 1 : ℕ) : ℝ) * permProb3 n k := by unfold permProb3; positivity
        linarith
      split_ifs with hk7
      · have hw := permWeight_le_sq (by omega) hkn
        have hksq : (k : ℝ) ^ 2 ≤ 49 := by
          have : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
          nlinarith
        have hw' : permWeight n k ≤ 49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) :=
          hw.trans (div_le_div_of_nonneg_right hksq (by positivity))
        have hfrac : Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) /
            (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) ≤ 2 * Real.log (n : ℝ) := by
          calc _ ≤ (2 * Real.log (n : ℝ)) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) := by gcongr
            _ ≤ (2 * Real.log (n : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
            _ = 2 * Real.log (n : ℝ) := div_one _
        calc permWeight n k * (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) /
              (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k))
            ≤ (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) * (2 * Real.log (n : ℝ)) :=
              mul_le_mul hw' hfrac (by
                apply div_nonneg
                · apply Real.log_nonneg; linarith
                · linarith) (by positivity)
          _ = (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) := mul_comm _ _
      · have hk8 : 8 ≤ k := by omega
        have hk_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
        have hp_ge : ((k : ℝ) / 2) ^ 3 / (n : ℝ) ^ 3 ≤ permProb3 n k := by
          unfold permProb3
          have hnum_ge : ((k : ℝ) / 2) ^ 3 ≤ (((k - 2) * (k - 3) * (k - 4) : ℕ) : ℝ) := by
            push_cast
            rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k),
              Nat.cast_sub (by omega : 4 ≤ k)]
            push_cast
            have a1 : (k : ℝ) / 2 ≤ (k : ℝ) - 2 := by linarith
            have a2 : (k : ℝ) / 2 ≤ (k : ℝ) - 3 := by linarith
            have a3 : (k : ℝ) / 2 ≤ (k : ℝ) - 4 := by linarith
            rw [pow_three]
            have hmul3 : (((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4)) =
                ((k : ℝ) - 2) * (((k : ℝ) - 3) * ((k : ℝ) - 4)) := by ring
            rw [hmul3]
            exact mul_le_mul a1 (mul_le_mul a2 a3 (by positivity) (by linarith)) (by positivity) (by linarith)
          have hden_le : (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
            have h1 : (n - 3) * (n - 4) * (n - 5) ≤ n ^ 3 := by
              rw [pow_three, mul_assoc]
              exact Nat.mul_le_mul (Nat.sub_le n 3) (Nat.mul_le_mul (Nat.sub_le n 4) (Nat.sub_le n 5))
            exact_mod_cast h1
          have hden_pos : (0 : ℝ) < (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ) := by
            have : 0 < (n - 3) * (n - 4) * (n - 5) := by
              have : 0 < n - 3 := by omega
              have : 0 < n - 4 := by omega
              have : 0 < n - 5 := by omega
              positivity
            exact_mod_cast this
          calc ((k : ℝ) / 2) ^ 3 / (n : ℝ) ^ 3
              ≤ (((k - 2) * (k - 3) * (k - 4) : ℕ) : ℝ) / (n : ℝ) ^ 3 := by gcongr
            _ ≤ (((k - 2) * (k - 3) * (k - 4) : ℕ) : ℝ) / (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        have hden_ge : (c : ℝ) * (k : ℝ) ^ 3 / (16 * (n : ℝ) ^ 3) ≤ 1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k := by
          have hc1_ge : (c : ℝ) / 2 ≤ ((c - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ c)]; push_cast; linarith
          have hmul := mul_le_mul hc1_ge hp_ge (by positivity) (by positivity)
          have heq : (c : ℝ) / 2 * (((k : ℝ) / 2) ^ 3 / (n : ℝ) ^ 3) =
              (c : ℝ) * (k : ℝ) ^ 3 / (16 * (n : ℝ) ^ 3) := by ring
          linarith
        have hquot : permWeight n k / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) ≤ 24 / ((c : ℝ) * (k : ℝ)) := by
          have hw := permWeight_le_sq (by omega) hkn
          calc permWeight n k / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)
              ≤ ((k : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) / ((c : ℝ) * (k : ℝ) ^ 3 / (16 * (n : ℝ) ^ 3)) :=
                div_le_div₀ (by positivity) hw (by positivity) hden_ge
            _ = (16 * (n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2) / ((c : ℝ) * (k : ℝ)) := by
                have : (n : ℝ) - 1 ≠ 0 := by linarith
                field_simp
            _ ≤ 24 / ((c : ℝ) * (k : ℝ)) := by
                gcongr
                rw [div_le_iff₀ (by nlinarith)]
                nlinarith
        have hlog_nn : 0 ≤ Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) :=
          Real.log_nonneg (by linarith)
        calc permWeight n k * (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) /
              (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k))
            = (permWeight n k / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) *
                Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) := by ring
          _ ≤ (24 / ((c : ℝ) * (k : ℝ))) * (2 * Real.log (n : ℝ)) :=
              mul_le_mul hquot hnum hlog_nn (by positivity)
          _ = (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))) := mul_comm _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    -- Split the if-then-else sum cleanly: ≤ (6 terms of small k) + (harmonic sum over Icc 1 n)
    have hsplit_ite :
        ∑ k ∈ Finset.Icc 2 (n - 1),
          (if k ≤ 7 then (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))
           else (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ)))) ≤
        (∑ _k ∈ Finset.Icc 2 7, (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))) +
        (∑ k ∈ Finset.Icc 8 (n - 1), (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ)))) := by
      have h1 : ∀ k ∈ Finset.Icc 2 (n - 1),
          (if k ≤ 7 then (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))
           else (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ)))) ≤
          (if k ∈ Finset.Icc 2 7 then (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) else 0) +
          (if k ∈ Finset.Icc 8 (n - 1) then (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))) else 0) := by
        intro k hk
        have hk' := Finset.mem_Icc.1 hk
        by_cases h7 : k ≤ 7
        · simp [h7, Finset.mem_Icc, hk'.1, show ¬(8 ≤ k) by omega]
        · simp [h7, Finset.mem_Icc, hk'.2, show 8 ≤ k by omega]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib]
      gcongr
      · rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
          (fun _ _ _ => by positivity)
      · rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
          (fun _ _ _ => by positivity)
    refine hsplit_ite.trans ?_
    have hpart1 :
        ∑ _k ∈ Finset.Icc 2 7, (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) ≤
        24 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((7 + 1 - 2 : ℕ) : ℝ) = 6 := by norm_num
      rw [hcard]
      have h1 : 6 * (2 * Real.log (n : ℝ) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))) =
          588 * Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by ring
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h25 : (25 : ℝ) * (c : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by nlinarith
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have hpart2 :
        ∑ k ∈ Finset.Icc 8 (n - 1), (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))) ≤
        76 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
      have heq : ∀ k ∈ Finset.Icc 8 (n - 1),
          (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))) =
          (48 * Real.log (n : ℝ) / (c : ℝ)) * (1 / (k : ℝ)) := fun k _ => by ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      have hsub : ∑ k ∈ Finset.Icc 8 (n - 1), (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) := by
        rcases lt_or_ge (n - 1) 8 with hn8 | hn8
        · have hempty : Finset.Icc 8 (n - 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          linarith
        · have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 (n - 1)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_Icc] at hx1 hx2; omega
          have hunion : Finset.Icc 1 7 ∪ Finset.Icc 8 (n - 1) = Finset.Icc 1 (n - 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hharm := harmonic_le_log (n - 1)
          rw [← hunion, Finset.sum_union hdisj] at hharm
          have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          rw [hcast] at hharm
          have hlow : (2 : ℝ) ≤ ∑ k ∈ (Finset.Icc 1 7 : Finset ℕ), (1 : ℝ) / (k : ℝ) := by
            have hset : (Finset.Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
            rw [hset]
            norm_num
          linarith
      calc (48 * Real.log (n : ℝ) / (c : ℝ)) * ∑ k ∈ Finset.Icc 8 (n - 1), (1 : ℝ) / (k : ℝ)
          ≤ (48 * Real.log (n : ℝ) / (c : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 48 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by ring
        _ ≤ 76 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by gcongr; norm_num
    calc (∑ _k ∈ Finset.Icc 2 7, (2 * Real.log (n : ℝ)) * (49 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))) +
          (∑ k ∈ Finset.Icc 8 (n - 1), (2 * Real.log (n : ℝ)) * (24 / ((c : ℝ) * (k : ℝ))))
        ≤ 24 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) + 76 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) :=
          add_le_add hpart1 hpart2
      _ = 100 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by ring
  -- Combine Step 1 + Claims A, B, C + sum_permWeight + sum_permWeight_three_log_le!
  refine hstep1.trans ?_
  rw [hrestrict]
  have hcombine :
      ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k *
        (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) - 1 +
         Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) ≤
      (∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * (Real.log (c : ℝ) - 1)) +
      (∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * (3 * Real.log ((k : ℝ) / ((n : ℝ) - 1)))) +
      (∑ k ∈ Finset.Icc 2 (n - 1), 3 / ((c : ℝ) * (k : ℝ))) +
      (∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k *
        (Real.log (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k + 2) / (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hw_nn : 0 ≤ permWeight n k := by unfold permWeight; positivity
    have hA := mul_le_mul_of_nonneg_left (hclaimA k hk) hw_nn
    have hB := hclaimB k hk
    linarith
  refine hcombine.trans ?_
  -- First sum: (1/3) * (log c - 1)
  have hsum1 : ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * (Real.log (c : ℝ) - 1) =
      (Real.log (c : ℝ) - 1) / 3 := by
    rw [← hrestrict (fun _ => Real.log (c : ℝ) - 1), ← Finset.sum_mul, sum_permWeight (by omega)]
    ring
  -- Second sum: ≤ -1/3 + 12 log n / n ≤ -1/3 + 12 (log n)^2 / c
  have hsum2 : ∑ k ∈ Finset.Icc 2 (n - 1), permWeight n k * (3 * Real.log ((k : ℝ) / ((n : ℝ) - 1))) ≤
      -(1 : ℝ) / 3 + 12 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
    refine (sum_permWeight_three_log_le hn).trans ?_
    have h1 : 12 * Real.log (n : ℝ) / (n : ℝ) ≤ 12 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Third sum: ∑_{k=2}^{n-1} 3 / (c * k) ≤ 3 * (log n + 1) / c ≤ 6 * (log n)^2 / c
  have hsum3 : ∑ k ∈ Finset.Icc 2 (n - 1), 3 / ((c : ℝ) * (k : ℝ)) ≤
      6 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
    have heq : ∀ k ∈ Finset.Icc 2 (n - 1), 3 / ((c : ℝ) * (k : ℝ)) = (3 / (c : ℝ)) * (1 / (k : ℝ)) :=
      fun k _ => by ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hsub : ∑ k ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / (k : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
          simp only [Finset.mem_Icc] at hx ⊢; omega) (fun _ _ _ => by positivity)
      have h2 := harmonic_le_log (n - 1)
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      rw [hcast] at h2
      linarith
    calc (3 / (c : ℝ)) * ∑ k ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / (k : ℝ)
        ≤ (3 / (c : ℝ)) * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 6 * Real.log (n : ℝ) / (c : ℝ) := by ring
      _ ≤ 6 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
          gcongr; nlinarith
  rw [hsum1]
  have h120 : 12 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) + 6 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) +
      100 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) ≤ 120 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by
    have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (c : ℝ) := by positivity
    have heq : 12 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) + 6 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) +
        100 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) = 118 * ((Real.log (n : ℝ)) ^ 2 / (c : ℝ)) := by ring
    have heq2 : 120 * (Real.log (n : ℝ)) ^ 2 / (c : ℝ) = 120 * ((Real.log (n : ℝ)) ^ 2 / (c : ℝ)) := by ring
    linarith
  linarith

end StsSubsystems.DiscreteConcavity

end
