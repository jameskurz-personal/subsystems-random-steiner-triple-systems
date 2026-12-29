module

public import StsSubsystems.DiscreteConcavity
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Finite max-entropy chain rule, Radhakrishnan's proof of Brégman–Minc, and `pm(H)^2 ≤ per(A_H)`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves three completely self-contained, zero-measure-theory foundations:
1. `log_card_le_sum_log_branch`: Finite max-entropy chain rule on any finite nonempty set `S`
   using only `Real.log_le_sub_one_of_pos` (powers both Brégman–Minc and Theorem 2 Step 1!).
2. `bregman_minc`: For any finite simple graph (or `{0,1}`-relation `A : α → α → Prop`),
   the set `P` of permutations `σ` with `∀ i, A i (σ i)` satisfies
   `log |P| ≤ ∑ i, log(d_i!) / d_i` (when `P` is nonempty).
3. `log_pm_le_sum_discreteA`: For any finite simple graph `H` on `ι` admitting at least one
   perfect matching (`pm(H) ≥ 1`),
   `log pm(H) ≤ ∑ x : ι, discreteA (H.degree x)`.
-/

@[expose] public section

namespace StsSubsystems.BregmanMatching

open Finset PalomarStsSubsystems
open scoped Classical

/-! ### 1. Finite max-entropy chain rule (one-step and multi-step) -/

/-- One-step finite max-entropy inequality: for any finite nonempty `S` and any `f : α → β` with
`|image f S| ≤ N` (where `N ≥ 1`),
`∑ s ∈ S, log(|S| / |{s' ∈ S | f s' = f s}|) ≤ |S| * log N`. -/
lemma sum_log_fiber_le {α β : Type*} [DecidableEq β] (S : Finset α) (hS : S.Nonempty)
    (f : α → β) (N : ℕ) (hN : (S.image f).card ≤ N) :
    ∑ s ∈ S, Real.log ((S.card : ℝ) / ((S.filter fun s' => f s' = f s).card : ℝ)) ≤
      (S.card : ℝ) * Real.log (N : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have him_pos : 0 < (S.image f).card := (hS.image f).card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (him_pos.trans_le hN)
  -- Group by b ∈ S.image f
  have hgroup :
      ∑ s ∈ S, Real.log ((S.card : ℝ) / ((S.filter fun s' => f s' = f s).card : ℝ)) =
      ∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) *
        Real.log ((S.card : ℝ) / ((S.filter fun s => f s = b).card : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun s hs => Finset.mem_image_of_mem f hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconst : ∀ s ∈ S.filter (fun s => f s = b),
        Real.log ((S.card : ℝ) / ((S.filter fun s' => f s' = f s).card : ℝ)) =
        Real.log ((S.card : ℝ) / ((S.filter fun s' => f s' = b).card : ℝ)) := by
      intro s hs
      rw [(Finset.mem_filter.1 hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_card : ∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) = (S.card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image f S]
  rw [hgroup, ← sub_nonpos]
  calc (∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) *
          Real.log ((S.card : ℝ) / ((S.filter fun s => f s = b).card : ℝ))) -
        (S.card : ℝ) * Real.log (N : ℝ)
      = ∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) *
          (Real.log ((S.card : ℝ) / ((S.filter fun s => f s = b).card : ℝ)) - Real.log (N : ℝ)) := by
        rw [← hsum_card, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) *
          Real.log ((S.card : ℝ) / ((N : ℝ) * ((S.filter fun s => f s = b).card : ℝ))) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rcases Finset.mem_image.1 hb with ⟨s, hs, rfl⟩
        have hmem : s ∈ S.filter (fun s' => f s' = f s) := Finset.mem_filter.2 ⟨hs, rfl⟩
        have hfpos : (0 : ℝ) < ((S.filter fun s' => f s' = f s).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 ⟨s, hmem⟩
        congr 1
        rw [← Real.log_div (by positivity) hNpos.ne', div_div, mul_comm]
    _ ≤ ∑ b ∈ S.image f, ((S.filter fun s => f s = b).card : ℝ) *
          ((S.card : ℝ) / ((N : ℝ) * ((S.filter fun s => f s = b).card : ℝ)) - 1) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rcases Finset.mem_image.1 hb with ⟨s, hs, rfl⟩
        have hmem : s ∈ S.filter (fun s' => f s' = f s) := Finset.mem_filter.2 ⟨hs, rfl⟩
        have hfpos : (0 : ℝ) < ((S.filter fun s' => f s' = f s).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 ⟨s, hmem⟩
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hfpos.le
    _ = ∑ b ∈ S.image f, ((S.card : ℝ) / (N : ℝ) - ((S.filter fun s => f s = b).card : ℝ)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rcases Finset.mem_image.1 hb with ⟨s, hs, rfl⟩
        have hmem : s ∈ S.filter (fun s' => f s' = f s) := Finset.mem_filter.2 ⟨hs, rfl⟩
        have hfpos : ((S.filter fun s' => f s' = f s).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 ⟨s, hmem⟩).ne'
        field_simp
    _ = ((S.image f).card : ℝ) * ((S.card : ℝ) / (N : ℝ)) - (S.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_card]
    _ ≤ (N : ℝ) * ((S.card : ℝ) / (N : ℝ)) - (S.card : ℝ) := by gcongr
    _ = 0 := by field_simp; ring

/-- **Multi-step finite max-entropy chain rule.**
Given a finite nonempty set `S`, a sequence of `m` projections `f : (j : Fin m) → α → β j` that
jointly identify every element of `S` (injective on `S`), and a branching bound `N : (j : Fin m) → α → ℕ`
such that on every prefix fiber `F_j(s) = {s' ∈ S | ∀ i < j, f i s' = f i s}`:
1. `N j s' = N j s` for all `s' ∈ F_j(s)`, and
2. `|(F_j(s)).image (f j)| ≤ N j s`,
then `log |S| ≤ (1 / |S|) * ∑ s ∈ S, ∑ j : Fin m, log (N j s)`. -/
theorem log_card_le_avg_sum_log_branch {α : Type*} {m : ℕ} {β : Fin m → Type*}
    [∀ j, DecidableEq (β j)] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty)
    (f : (j : Fin m) → α → β j)
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, (∀ j, f j s₁ = f j s₂) → s₁ = s₂)
    (N : (j : Fin m) → α → ℕ)
    (hN_const : ∀ (j : Fin m) (s s' : α), s ∈ S → s' ∈ S →
      (∀ i : Fin m, i.1 < j.1 → f i s' = f i s) → N j s' = N j s)
    (hN_bound : ∀ (j : Fin m) (s : α), s ∈ S →
      ((S.filter fun s' => ∀ i : Fin m, i.1 < j.1 → f i s' = f i s).image (f j)).card ≤ N j s) :
    Real.log (S.card : ℝ) ≤ (∑ s ∈ S, ∑ j : Fin m, Real.log (N j s : ℝ)) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  rw [le_div_iff₀ hSpos]
  -- Define prefix fibers P k s = {s' ∈ S | ∀ i : Fin m, i.1 < k → f i s' = f i s} for 0 ≤ k ≤ m.
  let P : ℕ → α → Finset α := fun k s => S.filter fun s' => ∀ i : Fin m, i.1 < k → f i s' = f i s
  have hP0 : ∀ s ∈ S, P 0 s = S := fun s _ => by
    ext s'; simp [P]
  have hPm : ∀ s ∈ S, (P m s).card = 1 := fun s hs => by
    have heq : P m s = {s} := by
      ext s'
      simp only [P, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hs', h⟩ => hinj s' hs' s hs (fun j => h j j.2),
        fun h => by subst h; exact ⟨hs, fun _ _ => rfl⟩⟩
    rw [heq, Finset.card_singleton]
  have hPpos : ∀ (k : ℕ) (s : α), s ∈ S → 0 < (P k s).card := fun k s hs =>
    Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, fun _ _ => rfl⟩⟩
  -- Telescoping: for every s ∈ S, log |S| = ∑ j : Fin m, log (|P j.1 s| / |P (j.1 + 1) s|).
  have htelesc : ∀ s ∈ S, Real.log (S.card : ℝ) =
      ∑ j : Fin m, Real.log (((P j.1 s).card : ℝ) / ((P (j.1 + 1) s).card : ℝ)) := by
    intro s hs
    have hlog_sub : ∀ k : ℕ, Real.log (((P k s).card : ℝ) / ((P (k + 1) s).card : ℝ)) =
        Real.log ((P k s).card : ℝ) - Real.log ((P (k + 1) s).card : ℝ) := fun k =>
      Real.log_div (by exact_mod_cast (hPpos k s hs).ne') (by exact_mod_cast (hPpos (k + 1) s hs).ne')
    simp_rw [hlog_sub]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log ((P k s).card : ℝ) - Real.log ((P (k + 1) s).card : ℝ)) m]
    rw [Finset.sum_range_sub' (fun k => Real.log ((P k s).card : ℝ)) m]
    rw [hP0 s hs, hPm s hs, Nat.cast_one, Real.log_one, sub_zero]
  -- Sum over s ∈ S and swap with j : Fin m
  calc Real.log (S.card : ℝ) * (S.card : ℝ)
      = ∑ s ∈ S, Real.log (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ s ∈ S, ∑ j : Fin m, Real.log (((P j.1 s).card : ℝ) / ((P (j.1 + 1) s).card : ℝ)) :=
        Finset.sum_congr rfl htelesc
    _ = ∑ j : Fin m, ∑ s ∈ S, Real.log (((P j.1 s).card : ℝ) / ((P (j.1 + 1) s).card : ℝ)) :=
        Finset.sum_comm
    _ ≤ ∑ j : Fin m, ∑ s ∈ S, Real.log (N j s : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        -- Partition S by the prefix map `pref j s := fun i : {i : Fin m // i.1 < j.1} => f i.1 s`
        let pref : α → ({i : Fin m // i.1 < j.1} → Σ i : Fin m, β i) :=
          fun s i => ⟨i.1, f i.1 s⟩
        have hP_eq : ∀ s ∈ S, P j.1 s = S.filter (fun s' => pref s' = pref s) := by
          intro s _
          ext s'
          simp only [P, Finset.mem_filter, pref, funext_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and,
            Subtype.forall]
        have hPsucc_eq : ∀ s ∈ S, P (j.1 + 1) s = (P j.1 s).filter (fun s' => f j s' = f j s) := by
          intro s _
          ext s'
          simp only [P, Finset.mem_filter]
          constructor
          · rintro ⟨hs', h⟩
            exact ⟨⟨hs', fun i hi => h i (by omega)⟩, h j (by omega)⟩
          · rintro ⟨⟨hs', h1⟩, h2⟩
            refine ⟨hs', fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
            · exact h1 i hlt
            · have hij : i = j := Fin.ext heq
              subst hij; exact h2
        -- Group sum over S by fibers of `pref`
        rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (fun s hs => Finset.mem_image_of_mem pref hs)]
        rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (fun s hs => Finset.mem_image_of_mem pref hs)]
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_image.1 hp with ⟨s₀, hs₀, rfl⟩
        have hF_eq : S.filter (fun s' => pref s' = pref s₀) = P j.1 s₀ := (hP_eq s₀ hs₀).symm
        rw [hF_eq]
        have hF_ne : (P j.1 s₀).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, fun _ _ => rfl⟩⟩
        have hlhs :
            ∑ s ∈ P j.1 s₀, Real.log (((P j.1 s).card : ℝ) / ((P (j.1 + 1) s).card : ℝ)) =
            ∑ s ∈ P j.1 s₀, Real.log (((P j.1 s₀).card : ℝ) / (((P j.1 s₀).filter fun s' => f j s' = f j s).card : ℝ)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsS : s ∈ S := (Finset.mem_filter.1 hs).1
          have hps : pref s = pref s₀ := by
            rw [← hF_eq] at hs; exact (Finset.mem_filter.1 hs).2
          have hsame : P j.1 s = P j.1 s₀ := by rw [hP_eq s hsS, hP_eq s₀ hs₀, hps]
          rw [hPsucc_eq s hsS, hsame]
        have hrhs : ∑ s ∈ P j.1 s₀, Real.log (N j s : ℝ) = ((P j.1 s₀).card : ℝ) * Real.log (N j s₀ : ℝ) := by
          have hconst : ∀ s ∈ P j.1 s₀, Real.log (N j s : ℝ) = Real.log (N j s₀ : ℝ) := by
            intro s hs
            have h1 := Finset.mem_filter.1 hs
            rw [hN_const j s₀ s hs₀ h1.1 h1.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hlhs, hrhs]
        exact sum_log_fiber_le (P j.1 s₀) hF_ne (f j) (N j s₀) (hN_bound j s₀ hs₀)
    _ = ∑ s ∈ S, ∑ j : Fin m, Real.log (N j s : ℝ) := Finset.sum_comm

/-! ### 2. Radhakrishnan's proof of Brégman–Minc -/

/-- Exact rank-uniformity identity for a subset `T ⊆ Fin m` and element `r ∈ T`:
averaging `log |{t ∈ T | π r ≤ π t}|` over all permutations `π : Equiv.Perm (Fin m)` equals
`log(|T|!) / |T|`. -/
lemma avg_log_remaining_perm {m : ℕ} (T : Finset (Fin m)) (r : Fin m) (hr : r ∈ T) :
    (∑ π : Equiv.Perm (Fin m),
      Real.log (((T.filter fun t => π r ≤ π t).card : ℝ))) / (m.factorial : ℝ) =
      Real.log (T.card.factorial : ℝ) / (T.card : ℝ) := by
  have hTpos : 0 < T.card := Finset.card_pos.2 ⟨r, hr⟩
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  -- Group permutations by `k := |{t ∈ T | π r ≤ π t}| ∈ {1, ..., |T|}`!
  -- Better: every choice of `t₀ ∈ T` induces a bijection on `Perm (Fin m)` via right-multiplication
  -- by `Equiv.swap r t₀`, which preserves the multiset `{π t | t ∈ T}` and moves `r` to `t₀`!
  -- Therefore the sum of `log |{t ∈ T | π r ≤ π t}|` over `π` is INDEPENDENT of `r ∈ T`!
  have hsymm : ∀ t₀ ∈ T,
      ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π r ≤ π t).card : ℝ)) =
      ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π t₀ ≤ π t).card : ℝ)) := by
    intro t₀ ht₀
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap r t₀)) _ _ fun π => ?_
    congr 2
    refine Finset.card_bij (fun t _ => Equiv.swap r t₀ t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨?_, ?_⟩
      · by_cases htr : t = r
        · subst htr; simp [ht₀]
        · by_cases htt0 : t = t₀
          · subst htt0; simp [hr]
          · simp [Equiv.swap_apply_of_ne_of_ne htr htt0, ht.1]
      · change (π * Equiv.swap r t₀) t₀ ≤ (π * Equiv.swap r t₀) (Equiv.swap r t₀ t)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_self]
        exact ht.2
    · intro t₁ _ t₂ _ h; exact (Equiv.swap r t₀).injective h
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨Equiv.swap r t₀ t, Finset.mem_filter.2 ⟨?_, ?_⟩, Equiv.swap_apply_self _ _ _⟩
      · by_cases htr : t = r
        · subst htr; simp [ht₀]
        · by_cases htt0 : t = t₀
          · subst htt0; simp [hr]
          · simp [Equiv.swap_apply_of_ne_of_ne htr htt0, ht.1]
      · have ht2 : (π * Equiv.swap r t₀) t₀ ≤ (π * Equiv.swap r t₀) t := ht.2
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at ht2
        exact ht2
  -- Sum over all `t₀ ∈ T`: for EVERY fixed `π`, the set `{|{t ∈ T | π t₀ ≤ π t}| : t₀ ∈ T}`
  -- is a bijection with `{1, ..., |T|}`, so `∑ t₀ ∈ T, log |{t ∈ T | π t₀ ≤ π t}| = log(|T|!)`!
  have hinner : ∀ π : Equiv.Perm (Fin m),
      ∑ t₀ ∈ T, Real.log (((T.filter fun t => π t₀ ≤ π t).card : ℝ)) =
        Real.log (T.card.factorial : ℝ) := by
    intro π
    -- Map `t₀ ∈ T` to `k(t₀) = (T.filter fun t => π t₀ ≤ π t).card ∈ Icc 1 T.card`!
    -- Even simpler: let `e : Fin T.card ≃o T` be the order isomorphism induced by `t ↦ π t`!
    -- Actually `Finset.orderEmbOfFin` on `T.image π` gives the bijection directly!
    have hbij : ∑ t₀ ∈ T, Real.log (((T.filter fun t => π t₀ ≤ π t).card : ℝ)) =
        ∑ k ∈ Finset.Icc 1 T.card, Real.log (k : ℝ) := by
      let S := T.image π
      have hScard : S.card = T.card := Finset.card_image_of_injective T π.injective
      let g : Fin m → ℕ := fun t₀ => (T.filter fun t => π t₀ ≤ π t).card
      -- Show `g` maps `T` bijectively onto `Icc 1 T.card`!
      have hg_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, g t₁ = g t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        have hne' : π t₁ ≠ π t₂ := π.injective.ne hne
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hss : T.filter (fun t => π t₂ ≤ π t) ⊂ T.filter (fun t => π t₁ ≤ π t) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1,
              le_trans hlt.le (Finset.mem_filter.1 ht).2⟩, fun h => ?_⟩
            have hmem : t₁ ∈ T.filter (fun t => π t₁ ≤ π t) := Finset.mem_filter.2 ⟨ht₁, le_rfl⟩
            rw [← h] at hmem
            exact not_le_of_gt hlt (Finset.mem_filter.1 hmem).2
          have := Finset.card_lt_card hss
          dsimp only [g] at heq; omega
        · have hss : T.filter (fun t => π t₁ ≤ π t) ⊂ T.filter (fun t => π t₂ ≤ π t) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1,
              le_trans hgt.le (Finset.mem_filter.1 ht).2⟩, fun h => ?_⟩
            have hmem : t₂ ∈ T.filter (fun t => π t₂ ≤ π t) := Finset.mem_filter.2 ⟨ht₂, le_rfl⟩
            rw [← h] at hmem
            exact not_le_of_gt hgt (Finset.mem_filter.1 hmem).2
          have := Finset.card_lt_card hss
          dsimp only [g] at heq; omega
      have hg_mem : ∀ t₀ ∈ T, g t₀ ∈ Finset.Icc 1 T.card := by
        intro t₀ ht₀
        rw [Finset.mem_Icc]
        exact ⟨Finset.card_pos.2 ⟨t₀, Finset.mem_filter.2 ⟨ht₀, le_rfl⟩⟩,
          Finset.card_le_card (Finset.filter_subset _ _)⟩
      have him_eq : T.image g = Finset.Icc 1 T.card := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_image.1 hx with ⟨t₀, ht₀, rfl⟩; exact hg_mem t₀ ht₀
        · rw [Finset.card_image_of_injOn hg_inj, Nat.card_Icc]; omega
      rw [← him_eq, Finset.sum_image hg_inj]
    rw [hbij]
    -- `∑ k ∈ Icc 1 d, log k = log(d!)`
    clear hbij hsymm hr hTpos hTcard_pos
    induction T.card with
    | zero => simp
    | succ d ih =>
      rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih, Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos d).ne')]
  -- Average over `t₀ ∈ T`!
  have havg : (T.card : ℝ) * ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π r ≤ π t).card : ℝ)) =
      (m.factorial : ℝ) * Real.log (T.card.factorial : ℝ) := by
    calc (T.card : ℝ) * ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π r ≤ π t).card : ℝ))
        = ∑ _t₀ ∈ T, ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π r ≤ π t).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ t₀ ∈ T, ∑ π : Equiv.Perm (Fin m), Real.log (((T.filter fun t => π t₀ ≤ π t).card : ℝ)) :=
          Finset.sum_congr rfl hsymm
      _ = ∑ π : Equiv.Perm (Fin m), ∑ t₀ ∈ T, Real.log (((T.filter fun t => π t₀ ≤ π t).card : ℝ)) :=
          Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin m), Real.log (T.card.factorial : ℝ) :=
          Finset.sum_congr rfl fun π _ => hinner π
      _ = (m.factorial : ℝ) * Real.log (T.card.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_div_iff hfact_pos.ne' hTcard_pos.ne']
  linarith

open Classical in
/-- **Brégman–Minc theorem** (in logarithmic form for `{0, 1}`-relations on `Fin m`):
If `P = {σ : Equiv.Perm (Fin m) | ∀ i, A i (σ i)}` is nonempty, then
`log |P| ≤ ∑ i : Fin m, log(d_i!) / d_i`, where `d_i = |{j | A i j}|`. -/
theorem bregman_minc {m : ℕ} (A : Fin m → Fin m → Prop)
    (P : Finset (Equiv.Perm (Fin m)))
    (hP_def : ∀ σ, σ ∈ P ↔ ∀ i, A i (σ i))
    (hP : P.Nonempty) :
    Real.log (P.card : ℝ) ≤
      ∑ i : Fin m, Real.log (((Finset.univ.filter (A i)).card.factorial : ℝ)) /
        ((Finset.univ.filter (A i)).card : ℝ) := by
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP.card_pos
  -- For EVERY fixed permutation `π : Equiv.Perm (Fin m)` (interpreting `π i` as the exposure rank of row `i`,
  -- i.e. row `π.symm j` is exposed at step `j`), apply `log_card_le_avg_sum_log_branch`!
  have hper_pi : ∀ π : Equiv.Perm (Fin m),
      Real.log (P.card : ℝ) ≤
      (∑ σ ∈ P, ∑ i : Fin m,
        Real.log ((((Finset.univ.filter (A i)).filter fun c => π i ≤ π (σ.symm c)).card : ℝ))) /
        (P.card : ℝ) := by
    intro π
    let f : (j : Fin m) → Equiv.Perm (Fin m) → Fin m := fun j σ => σ (π.symm j)
    let N : (j : Fin m) → Equiv.Perm (Fin m) → ℕ := fun j σ =>
      ((Finset.univ.filter (A (π.symm j))).filter fun c =>
        ∀ i : Fin m, i.1 < j.1 → c ≠ σ (π.symm i)).card
    have hbranch := log_card_le_avg_sum_log_branch P hP f
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun x => by
        have := h (π x); simpa [f] using this)
      N
      (fun j σ σ' _ _ hpre => by
        dsimp only [N]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => forall_congr' fun i =>
          imp_congr_right fun hi => by
            have h' : σ' (π.symm i) = σ (π.symm i) := hpre i hi
            rw [h'])
      (fun j σ hσ => by
        -- Every `σ'` in the prefix fiber satisfies `A (π.symm j) (σ' (π.symm j))` and
        -- `σ' (π.symm j) ≠ σ' (π.symm i) = σ (π.symm i)` for `i < j`!
        refine Finset.card_le_card fun c hc => ?_
        rcases Finset.mem_image.1 hc with ⟨σ', hσ', rfl⟩
        rw [Finset.mem_filter] at hσ'
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP_def σ').1 hσ'.1 (π.symm j)⟩, ?_⟩
        intro i hi heq
        have h' : σ' (π.symm i) = σ (π.symm i) := hσ'.2 i hi
        dsimp only [f] at heq
        rw [← h'] at heq
        have := π.symm.injective (σ'.injective heq)
        exact absurd (congrArg Fin.val this) (Nat.ne_of_gt hi))
    refine hbranch.trans ?_
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => ?_) hPpos.le
    -- Reindex `j : Fin m` by `i = π.symm j` and note `N j σ = |{c | A (π.symm j) c ∧ π (π.symm j) ≤ π (σ.symm c)}|`!
    rw [← Fintype.sum_equiv π.symm
      (fun j => Real.log ((((Finset.univ.filter (A (π.symm j))).filter fun c =>
        π (π.symm j) ≤ π (σ.symm c)).card : ℝ)))
      (fun i => Real.log ((((Finset.univ.filter (A i)).filter fun c =>
        π i ≤ π (σ.symm c)).card : ℝ)))
      (fun _ => rfl)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcard_eq : N j σ = ((Finset.univ.filter (A (π.symm j))).filter fun c =>
        π (π.symm j) ≤ π (σ.symm c)).card := by
      dsimp only [N]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        have := h (π (σ.symm c)) hlt
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this
        exact this rfl
      · intro hle i hi heq
        have h1 : σ.symm c = π.symm i := by rw [heq, Equiv.symm_apply_apply]
        rw [h1, Equiv.apply_symm_apply] at hle
        exact not_le_of_gt hi hle
    rw [hcard_eq]
  -- Average `hper_pi` over all `π : Equiv.Perm (Fin m)`!
  have hsum_pi : (m.factorial : ℝ) * Real.log (P.card : ℝ) ≤
      ∑ π : Equiv.Perm (Fin m),
        (∑ σ ∈ P, ∑ i : Fin m,
          Real.log ((((Finset.univ.filter (A i)).filter fun c => π i ≤ π (σ.symm c)).card : ℝ))) /
        (P.card : ℝ) := by
    calc (m.factorial : ℝ) * Real.log (P.card : ℝ)
        = ∑ _π : Equiv.Perm (Fin m), Real.log (P.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun π _ => hper_pi π
  simp_rw [div_eq_mul_inv] at hsum_pi
  rw [← Finset.sum_mul, ← div_eq_mul_inv, le_div_iff₀ hPpos] at hsum_pi
  rw [Finset.sum_comm] at hsum_pi
  -- For each fixed `σ ∈ P`, swap `∑ π` and `∑ i` and apply `avg_log_remaining_perm` to `T = {σ.symm c | A i c}`!
  have hfixed_sigma : ∀ σ ∈ P,
      ∑ π : Equiv.Perm (Fin m), ∑ i : Fin m,
        Real.log ((((Finset.univ.filter (A i)).filter fun c => π i ≤ π (σ.symm c)).card : ℝ)) =
      (m.factorial : ℝ) * ∑ i : Fin m,
        Real.log (((Finset.univ.filter (A i)).card.factorial : ℝ)) /
          ((Finset.univ.filter (A i)).card : ℝ) := by
    intro σ hσ
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let T : Finset (Fin m) := (Finset.univ.filter (A i)).image σ.symm
    have hTcard : T.card = (Finset.univ.filter (A i)).card :=
      Finset.card_image_of_injective _ σ.symm.injective
    have hiT : i ∈ T := Finset.mem_image.2 ⟨σ i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hP_def σ).1 hσ i⟩, Equiv.symm_apply_apply σ i⟩
    have hcard_eq : ∀ π : Equiv.Perm (Fin m),
        ((Finset.univ.filter (A i)).filter fun c => π i ≤ π (σ.symm c)).card =
        (T.filter fun t => π i ≤ π t).card := by
      intro π
      refine Finset.card_bij (fun c _ => σ.symm c) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_image_of_mem σ.symm hc.1, hc.2⟩
      · intro c₁ _ c₂ _ h; exact σ.symm.injective h
      · intro t ht
        rw [Finset.mem_filter] at ht
        rcases Finset.mem_image.1 ht.1 with ⟨c, hc, rfl⟩
        exact ⟨c, Finset.mem_filter.2 ⟨hc, ht.2⟩, rfl⟩
    simp_rw [hcard_eq]
    have havg := avg_log_remaining_perm T i hiT
    rw [hTcard] at havg
    rw [mul_comm]
    exact (div_eq_iff hfact_pos.ne').1 havg
  rw [Finset.sum_congr rfl hfixed_sigma, Finset.sum_const, nsmul_eq_mul] at hsum_pi
  have hmul_pos : (0 : ℝ) < (m.factorial : ℝ) * (P.card : ℝ) := mul_pos hfact_pos hPpos
  nlinarith

/-! ### 3. Alon–Friedland / Kahn–Lovász matching permanent inequality `pm(H)^2 ≤ per(A_H)` -/

/-- A perfect matching of a simple graph `H` on `Fin m`: a fixed-point-free involution `e`
such that `H.Adj x (e x)` for all `x`. -/
def IsPerfectMatching {m : ℕ} (H : SimpleGraph (Fin m)) (e : Equiv.Perm (Fin m)) : Prop :=
  (∀ x, e (e x) = x) ∧ (∀ x, H.Adj x (e x))

/-- Given two perfect matchings `M₁, M₂` of `H`, the alternating-cycle orientation constructs a
permutation `σ` supported on `H` from which `(M₁, M₂)` can be uniquely recovered. -/
theorem card_pm_sq_le_card_adj_perm {m : ℕ} (H : SimpleGraph (Fin m)) :
    (Fintype.card {e : Equiv.Perm (Fin m) // IsPerfectMatching H e}) ^ 2 ≤
      Fintype.card {σ : Equiv.Perm (Fin m) // ∀ x, H.Adj x (σ x)} := by
  classical
  -- Construct an explicit injection `(M₁, M₂) ↦ σ` via orbits of `g := M₂ * M₁`!
  let MType := {e : Equiv.Perm (Fin m) // IsPerfectMatching H e}
  let PType := {σ : Equiv.Perm (Fin m) // ∀ x, H.Adj x (σ x)}
  -- Helper: for any two fixed-point-free involutions `M₁, M₂`, define the orbit of `x` under `g = M₂ * M₁`
  let orbitG : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Fin m → Finset (Fin m) :=
    fun M₁ M₂ x => (Finset.range (m.factorial + 1)).image fun k => ((M₂ * M₁) ^ k) x
  have hmem_orbitG : ∀ M₁ M₂ x y, y ∈ orbitG M₁ M₂ x ↔ ∃ k : ℕ, ((M₂ * M₁) ^ k) x = y := by
    intro M₁ M₂ x y
    simp only [orbitG, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      have hord : orderOf (M₂ * M₁) ∣ m.factorial := by
        have h1 := orderOf_dvd_card (x := M₂ * M₁)
        simpa [Fintype.card_perm, Fintype.card_fin] using h1
      have hord_pos : 0 < orderOf (M₂ * M₁) := orderOf_pos (M₂ * M₁)
      have hord_le : orderOf (M₂ * M₁) ≤ m.factorial := Nat.le_of_dvd (Nat.factorial_pos m) hord
      refine ⟨k % orderOf (M₂ * M₁), Nat.lt_succ_of_lt ((Nat.mod_lt k hord_pos).trans_le hord_le), ?_⟩
      exact congrArg (fun p : Equiv.Perm (Fin m) => p x) (pow_mod_orderOf (M₂ * M₁) k)
  -- Key conjugation identity: `M₁ ((M₂ * M₁)^k x) = ((M₂ * M₁)⁻¹)^k (M₁ x)`
  have hconj : ∀ (M₁ M₂ : MType) (k : ℕ) (x : Fin m),
      M₁.1 (((M₂.1 * M₁.1) ^ k) x) = (((M₂.1 * M₁.1)⁻¹) ^ k) (M₁.1 x) := by
    intro M₁ M₂ k x
    have hM1 : M₁.1 * M₁.1 = 1 := Equiv.ext fun z => M₁.2.1 z
    have hM2 : M₂.1 * M₂.1 = 1 := Equiv.ext fun z => M₂.2.1 z
    have hM1_inv : M₁.1⁻¹ = M₁.1 := inv_eq_of_mul_eq_one_right hM1
    have hM2_inv : M₂.1⁻¹ = M₂.1 := inv_eq_of_mul_eq_one_right hM2
    have hstep : M₁.1 * (M₂.1 * M₁.1) = (M₂.1 * M₁.1)⁻¹ * M₁.1 := by
      rw [mul_inv_rev, hM1_inv, hM2_inv]; group
    have hpow : M₁.1 * (M₂.1 * M₁.1) ^ k = ((M₂.1 * M₁.1)⁻¹) ^ k * M₁.1 := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, hstep, ← mul_assoc]
    have := congrArg (fun p : Equiv.Perm (Fin m) => p x) hpow
    simpa [Equiv.Perm.mul_apply] using this
  -- Disjointness of `orbitG M₁ M₂ u` and `orbitG M₁ M₂ (M₁ u)`!
  have hdisj_orbits : ∀ (M₁ M₂ : MType) (u : Fin m),
      Disjoint (orbitG M₁.1 M₂.1 u) (orbitG M₁.1 M₂.1 (M₁.1 u)) := by
    intro M₁ M₂ u
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [hmem_orbitG] at hy1 hy2
    obtain ⟨a, rfl⟩ := hy1
    obtain ⟨b, hb⟩ := hy2
    -- Then `((M₂ * M₁)^(a + b)) (M₁ u) = ...` wait: `(M₂*M₁)^b (M₁ u) = (M₂*M₁)^a u`
    -- implies `M₁ u = (M₂*M₁)^{a - b} u` (as a zpow `z : ℤ`)!
    -- Apply `M₁`: `M₁ ((M₂*M₁)^z u) = (M₂*M₁)^{-z} (M₁ u)`!
    -- Easier: work with `zpow` directly!
    set g := M₂.1 * M₁.1
    have hM1 : M₁.1 * M₁.1 = 1 := Equiv.ext fun z => M₁.2.1 z
    have hM2 : M₂.1 * M₂.1 = 1 := Equiv.ext fun z => M₂.2.1 z
    have hM1_inv : M₁.1⁻¹ = M₁.1 := inv_eq_of_mul_eq_one_right hM1
    have hM2_inv : M₂.1⁻¹ = M₂.1 := inv_eq_of_mul_eq_one_right hM2
    have hstep_z : ∀ z : ℤ, M₁.1 * g ^ z = g ^ (-z) * M₁.1 := by
      intro z
      have h1 : M₁.1 * g * M₁.1⁻¹ = g⁻¹ := by
        rw [hM1_inv]; dsimp only [g]
        rw [mul_inv_rev, hM1_inv, hM2_inv, mul_assoc, mul_assoc, hM1, mul_one]
      have h2 : M₁.1 * g ^ z * M₁.1⁻¹ = (M₁.1 * g * M₁.1⁻¹) ^ z := by
        rw [conj_zpow]
      rw [h1, inv_zpow, ← zpow_neg] at h2
      calc M₁.1 * g ^ z = (M₁.1 * g ^ z * M₁.1⁻¹) * M₁.1 := by group
        _ = g ^ (-z) * M₁.1 := by rw [h2]
    have hrel : M₁.1 u = (g ^ ((a : ℤ) - (b : ℤ))) u := by
      have hb' : (g ^ (b : ℤ)) (M₁.1 u) = (g ^ (a : ℤ)) u := by simpa [zpow_natCast] using hb
      have := congrArg (g ^ (-(b : ℤ))) hb'
      simp only [← Equiv.Perm.mul_apply, ← zpow_add] at this
      simpa [sub_eq_add_neg, add_comm] using this
    set z : ℤ := (a : ℤ) - (b : ℤ)
    rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- z = 2k -> `M₁ (g^k u) = g^k u`, contradicting `H.Adj x (M₁ x)`!
      have hfix : M₁.1 ((g ^ k) u) = (g ^ k) u := by
        calc M₁.1 ((g ^ k) u) = (M₁.1 * g ^ k) u := rfl
          _ = (g ^ (-k) * M₁.1) u := by rw [hstep_z k]
          _ = (g ^ (-k)) (M₁.1 u) := rfl
          _ = (g ^ (-k)) ((g ^ z) u) := by rw [hrel]
          _ = (g ^ (-k + z)) u := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
          _ = (g ^ k) u := by congr 2; omega
      exact (H.ne_of_adj (M₁.2.2 ((g ^ k) u))) hfix.symm
    · -- z = 2k + 1 -> `M₂ (g^(k+1) u) = g^(k+1) u`, contradicting `H.Adj x (M₂ x)`!
      have hM2_eq : M₂.1 = g * M₁.1 := by dsimp only [g]; rw [mul_assoc, hM1, mul_one]
      have hfix : M₂.1 ((g ^ (k + 1)) u) = (g ^ (k + 1)) u := by
        calc M₂.1 ((g ^ (k + 1)) u) = (g * (M₁.1 * g ^ (k + 1))) u := by rw [hM2_eq, mul_assoc]; rfl
          _ = (g * (g ^ (-(k + 1)) * M₁.1)) u := by rw [hstep_z (k + 1)]
          _ = (g ^ (1 + -(k + 1))) (M₁.1 u) := by
              rw [← mul_assoc, ← zpow_one_add]; rfl
          _ = (g ^ (1 + -(k + 1) + z)) u := by
              rw [hrel, ← Equiv.Perm.mul_apply, ← zpow_add]
          _ = (g ^ (k + 1)) u := by congr 2; omega
      exact (H.ne_of_adj (M₂.2.2 ((g ^ (k + 1)) u))) hfix.symm
  -- Component of `x` in `M₁ ∪ M₂`: `C x = orbitG M₁ M₂ x ∪ orbitG M₁ M₂ (M₁ x)`
  let comp : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Fin m → Finset (Fin m) :=
    fun M₁ M₂ x => orbitG M₁ M₂ x ∪ orbitG M₁ M₂ (M₁ x)
  have hcomp_ne : ∀ M₁ M₂ x, (comp M₁ M₂ x).Nonempty := fun M₁ M₂ x =>
    ⟨x, Finset.mem_union_left _ ((hmem_orbitG M₁ M₂ x x).2 ⟨0, rfl⟩)⟩
  let umin : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Fin m → Fin m :=
    fun M₁ M₂ x => (comp M₁ M₂ x).min' (hcomp_ne M₁ M₂ x)
  -- Helper: `comp` is invariant under `M₁` and `M₂`!
  have hcomp_M1 : ∀ (M₁ M₂ : MType) (x : Fin m), comp M₁.1 M₂.1 (M₁.1 x) = comp M₁.1 M₂.1 x := by
    intro M₁ M₂ x
    dsimp only [comp]
    rw [M₁.2.1 x, Finset.union_comm]
  have hcomp_g : ∀ (M₁ M₂ : MType) (x : Fin m), comp M₁.1 M₂.1 ((M₂.1 * M₁.1) x) = comp M₁.1 M₂.1 x := by
    intro M₁ M₂ x
    have horb_g : ∀ z : Fin m, orbitG M₁.1 M₂.1 ((M₂.1 * M₁.1) z) = orbitG M₁.1 M₂.1 z := by
      intro z
      ext y
      simp only [hmem_orbitG]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, by rw [pow_succ]; rfl⟩
      · rintro ⟨k, rfl⟩
        rcases k with _ | k'
        · have hord := orderOf_pos (M₂.1 * M₁.1)
          refine ⟨orderOf (M₂.1 * M₁.1) - 1, ?_⟩
          have : (M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1) * (M₂.1 * M₁.1) = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          have := congrArg (fun p : Equiv.Perm (Fin m) => p z) this
          simpa [Equiv.Perm.mul_apply] using this
        · exact ⟨k', by rw [pow_succ]; rfl⟩
    have hM1g : M₁.1 ((M₂.1 * M₁.1) x) = (M₂.1 * M₁.1)⁻¹ (M₁.1 x) := by
      have := hconj M₁ M₂ 1 x; simpa using this
    have horb_ginv : ∀ z : Fin m, orbitG M₁.1 M₂.1 ((M₂.1 * M₁.1)⁻¹ z) = orbitG M₁.1 M₂.1 z := by
      intro z
      have := horb_g ((M₂.1 * M₁.1)⁻¹ z)
      simpa using this.symm
    dsimp only [comp]
    rw [horb_g x, hM1g, horb_ginv (M₁.1 x)]
  have hcomp_M2 : ∀ (M₁ M₂ : MType) (x : Fin m), comp M₁.1 M₂.1 (M₂.1 x) = comp M₁.1 M₂.1 x := by
    intro M₁ M₂ x
    have : M₂.1 x = (M₂.1 * M₁.1) (M₁.1 x) := by simp [Equiv.Perm.mul_apply, M₁.2.1 x]
    rw [this, hcomp_g, hcomp_M1]
  have humin_M1 : ∀ (M₁ M₂ : MType) (x : Fin m), umin M₁.1 M₂.1 (M₁.1 x) = umin M₁.1 M₂.1 x := by
    intro M₁ M₂ x; dsimp only [umin]; congr 1; exact hcomp_M1 M₁ M₂ x
  have humin_M2 : ∀ (M₁ M₂ : MType) (x : Fin m), umin M₁.1 M₂.1 (M₂.1 x) = umin M₁.1 M₂.1 x := by
    intro M₁ M₂ x; dsimp only [umin]; congr 1; exact hcomp_M2 M₁ M₂ x
  have hcomp_eq_of_mem : ∀ (M₁ M₂ : MType) (x y : Fin m),
      y ∈ comp M₁.1 M₂.1 x → comp M₁.1 M₂.1 y = comp M₁.1 M₂.1 x := by
    intro M₁ M₂ x y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · rw [hmem_orbitG] at h1; obtain ⟨k, rfl⟩ := h1
      clear hy
      induction k with
      | zero => rfl
      | succ j ih =>
        have : ((M₂.1 * M₁.1) ^ (j + 1)) x = (M₂.1 * M₁.1) (((M₂.1 * M₁.1) ^ j) x) := by
          rw [pow_succ']; rfl
        rw [this, hcomp_g, ih]
    · rw [hmem_orbitG] at h2; obtain ⟨k, rfl⟩ := h2
      clear hy
      induction k with
      | zero => exact hcomp_M1 M₁ M₂ x
      | succ j ih =>
        have : ((M₂.1 * M₁.1) ^ (j + 1)) (M₁.1 x) = (M₂.1 * M₁.1) (((M₂.1 * M₁.1) ^ j) (M₁.1 x)) := by
          rw [pow_succ']; rfl
        rw [this, hcomp_g, ih]
  have humin_eq_of_mem : ∀ (M₁ M₂ : MType) (x y : Fin m),
      y ∈ comp M₁.1 M₂.1 x → umin M₁.1 M₂.1 y = umin M₁.1 M₂.1 x := fun M₁ M₂ x y hy => by
    dsimp only [umin]; congr 1; exact hcomp_eq_of_mem M₁ M₂ x y hy
  -- Parity class `isEven M₁ M₂ x := x ∈ orbitG M₁ M₂ (umin M₁ M₂ x)`
  let isEven : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Fin m → Prop :=
    fun M₁ M₂ x => x ∈ orbitG M₁ M₂ (umin M₁ M₂ x)
  -- `M₁` and `M₂` both flip `isEven`!
  have hM1_flip : ∀ (M₁ M₂ : MType) (x : Fin m), isEven M₁.1 M₂.1 (M₁.1 x) ↔ ¬isEven M₁.1 M₂.1 x := by
    intro M₁ M₂ x
    dsimp only [isEven]
    rw [humin_M1 M₁ M₂ x]
    set u := umin M₁.1 M₂.1 x
    have hx_comp : x ∈ comp M₁.1 M₂.1 u := by
      have hu : u ∈ comp M₁.1 M₂.1 x := Finset.min'_mem _ _
      rw [hcomp_eq_of_mem M₁ M₂ x u hu]
      exact Finset.mem_union_left _ ((hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩)
    -- Show `M₁ x ∈ orbitG u ↔ x ∈ orbitG (M₁ u)`!
    have hM1_swap : M₁.1 x ∈ orbitG M₁.1 M₂.1 u ↔ x ∈ orbitG M₁.1 M₂.1 (M₁.1 u) := by
      simp only [hmem_orbitG]
      constructor
      · rintro ⟨k, hk⟩
        have h1 : x = (((M₂.1 * M₁.1)⁻¹) ^ k) (M₁.1 u) := by
          have := congrArg M₁.1 hk
          rw [M₁.2.1 x, hconj M₁ M₂ k u] at this
          exact this.symm
        have hord := orderOf_pos (M₂.1 * M₁.1)
        refine ⟨(k * (orderOf (M₂.1 * M₁.1) - 1)), ?_⟩
        -- Actually just use `(g⁻¹)^k = g^(k * (ord - 1))`
        have hinv_eq : (M₂.1 * M₁.1)⁻¹ = (M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
        rw [h1, hinv_eq, ← pow_mul, mul_comm]
      · rintro ⟨k, hk⟩
        have h1 : M₁.1 x = (((M₂.1 * M₁.1)⁻¹) ^ k) u := by
          have := congrArg M₁.1 hk
          rw [hconj M₁ M₂ k (M₁.1 u), M₁.2.1 u] at this
          exact this.symm
        have hord := orderOf_pos (M₂.1 * M₁.1)
        refine ⟨k * (orderOf (M₂.1 * M₁.1) - 1), ?_⟩
        have hinv_eq : (M₂.1 * M₁.1)⁻¹ = (M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
        rw [h1, hinv_eq, ← pow_mul, mul_comm]
    rw [hM1_swap]
    have hd := Finset.disjoint_left.1 (hdisj_orbits M₁ M₂ u)
    have hdisj_r := Finset.disjoint_right.1 (hdisj_orbits M₁ M₂ u)
    constructor
    · intro h2 h1; exact hd h1 h2
    · intro hn1
      rcases Finset.mem_union.1 hx_comp with h1 | h2
      · exact absurd h1 hn1
      · exact h2
  have hM2_flip : ∀ (M₁ M₂ : MType) (x : Fin m), isEven M₁.1 M₂.1 (M₂.1 x) ↔ ¬isEven M₁.1 M₂.1 x := by
    intro M₁ M₂ x
    have h1 : M₂.1 x = (M₂.1 * M₁.1) (M₁.1 x) := by simp [Equiv.Perm.mul_apply, M₁.2.1 x]
    have hg_pres : ∀ y, isEven M₁.1 M₂.1 ((M₂.1 * M₁.1) y) ↔ isEven M₁.1 M₂.1 y := by
      intro y
      dsimp only [isEven]
      have hu : umin M₁.1 M₂.1 ((M₂.1 * M₁.1) y) = umin M₁.1 M₂.1 y := by
        dsimp only [umin]; congr 1; exact hcomp_g M₁ M₂ y
      rw [hu]
      simp only [hmem_orbitG]
      constructor
      · rintro ⟨k, hk⟩
        have hord := orderOf_pos (M₂.1 * M₁.1)
        refine ⟨k + (orderOf (M₂.1 * M₁.1) - 1), ?_⟩
        have : ((M₂.1 * M₁.1) ^ (k + (orderOf (M₂.1 * M₁.1) - 1))) (umin M₁.1 M₂.1 y) =
            ((M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1)) (((M₂.1 * M₁.1) ^ k) (umin M₁.1 M₂.1 y)) := by
          rw [add_comm, pow_add]; rfl
        rw [this, hk]
        have hpow1 : (M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1) * (M₂.1 * M₁.1) = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
        have := congrArg (fun p : Equiv.Perm (Fin m) => p y) hpow1
        simpa [Equiv.Perm.mul_apply] using this
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hk]⟩
    rw [h1, hg_pres (M₁.1 x), hM1_flip M₁ M₂ x]
  -- Define the forward map `φ : MType × MType → PType`!
  let fwd : MType × MType → Fin m → Fin m := fun p x =>
    if isEven p.1.1 p.2.1 x then p.1.1 x else p.2.1 x
  let bwd : MType × MType → Fin m → Fin m := fun p x =>
    if isEven p.1.1 p.2.1 x then p.2.1 x else p.1.1 x
  have hfb : ∀ p x, bwd p (fwd p x) = x := by
    intro ⟨M₁, M₂⟩ x
    dsimp only [fwd, bwd]
    split_ifs with h1 h2 h3
    · exact absurd h1 ((hM1_flip M₁ M₂ x).1 h2)
    · exact M₁.2.1 x
    · exact M₂.2.1 x
    · exact absurd ((hM2_flip M₁ M₂ x).2 h1) h3
  have hbf : ∀ p x, fwd p (bwd p x) = x := by
    intro ⟨M₁, M₂⟩ x
    dsimp only [fwd, bwd]
    split_ifs with h1 h2 h3
    · exact absurd h1 ((hM2_flip M₁ M₂ x).1 h2)
    · exact M₂.2.1 x
    · exact M₁.2.1 x
    · exact absurd ((hM1_flip M₁ M₂ x).2 h1) h3
  let toPerm : MType × MType → PType := fun p =>
    ⟨⟨fwd p, bwd p, hfb p, hbf p⟩, fun x => by
      dsimp only [Equiv.coe_fn_mk, fwd]
      split_ifs
      · exact p.1.2.2 x
      · exact p.2.2.2 x⟩
  -- Prove `toPerm` is injective!
  -- Key: for any `p = (M₁, M₂)`, `σ = toPerm p`, the orbit of `x` under `σ` equals `comp M₁ M₂ x`
  -- AND `isEven M₁ M₂ x ↔ ∃ k, (σ ^ (2 * k)) (umin_σ x) = x`!
  have hstep2 : ∀ (p : MType × MType) (x : Fin m),
      isEven p.1.1 p.2.1 x → (toPerm p).1 ((toPerm p).1 x) = (p.2.1 * p.1.1) x := by
    intro ⟨M₁, M₂⟩ x hx
    change fwd (M₁, M₂) (fwd (M₁, M₂) x) = M₂.1 (M₁.1 x)
    have hnot : ¬isEven M₁.1 M₂.1 (M₁.1 x) := (hM1_flip M₁ M₂ x).not.2 (not_not.2 hx)
    simp [fwd, hx, hnot]
  have hpow2 : ∀ (p : MType × MType) (k : ℕ) (x : Fin m),
      isEven p.1.1 p.2.1 x → ((toPerm p).1 ^ (2 * k)) x = ((p.2.1 * p.1.1) ^ k) x := by
    intro ⟨M₁, M₂⟩ k x hx
    induction k with
    | zero => simp
    | succ j ih =>
      have hj : isEven M₁.1 M₂.1 (((M₂.1 * M₁.1) ^ j) x) := by
        -- Prove by induction on j
        clear ih
        induction j with
        | zero => exact hx
        | succ r ihr =>
          have h1 : ((M₂.1 * M₁.1) ^ (r + 1)) x = M₂.1 (M₁.1 (((M₂.1 * M₁.1) ^ r) x)) := by
            rw [pow_succ']; rfl
          rw [h1, hM2_flip, hM1_flip, not_not]
          exact ihr
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, pow_two, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih, hstep2 (M₁, M₂) _ hj, pow_succ']
      rfl
  have hsigma_orbit : ∀ (p : MType × MType) (x y : Fin m),
      (∃ k : ℕ, ((toPerm p).1 ^ k) x = y) ↔ y ∈ comp p.1.1 p.2.1 x := by
    intro ⟨M₁, M₂⟩ x y
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact Finset.mem_union_left _ ((hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩)
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set z := ((toPerm (M₁, M₂)).1 ^ j) x
        change fwd (M₁, M₂) z ∈ comp M₁.1 M₂.1 x
        have hcz : comp M₁.1 M₂.1 z = comp M₁.1 M₂.1 x := hcomp_eq_of_mem M₁ M₂ x z ih
        rw [← hcz]
        dsimp only [fwd]
        split_ifs
        · exact Finset.mem_union_right _ ((hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩)
        · rw [← hcomp_M2 M₁ M₂ z]
          exact Finset.mem_union_left _ ((hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩)
    · intro hy
      set σ := (toPerm (M₁, M₂)).1
      set u := umin M₁.1 M₂.1 x
      have hu_mem : u ∈ comp M₁.1 M₂.1 x := Finset.min'_mem _ _
      have hcu : comp M₁.1 M₂.1 u = comp M₁.1 M₂.1 x := hcomp_eq_of_mem M₁ M₂ x u hu_mem
      have hu_even : isEven M₁.1 M₂.1 u := by
        dsimp only [isEven]
        rw [humin_eq_of_mem M₁ M₂ x u hu_mem]
        exact (hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩
      have hreach_from_u : ∀ z ∈ comp M₁.1 M₂.1 u, ∃ k : ℕ, (σ ^ k) u = z := by
        intro z hz
        rcases Finset.mem_union.1 hz with h1 | h2
        · rw [hmem_orbitG] at h1; obtain ⟨k, rfl⟩ := h1
          exact ⟨2 * k, hpow2 (M₁, M₂) k u hu_even⟩
        · rw [hmem_orbitG] at h2; obtain ⟨k, rfl⟩ := h2
          have hord := orderOf_pos (M₂.1 * M₁.1)
          have hinv : (M₂.1 * M₁.1)⁻¹ = (M₂.1 * M₁.1) ^ (orderOf (M₂.1 * M₁.1) - 1) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          set r := k * (orderOf (M₂.1 * M₁.1) - 1)
          have hpt : ((M₂.1 * M₁.1) ^ k) (M₁.1 u) = M₁.1 (((M₂.1 * M₁.1) ^ r) u) := by
            have hc := congrArg M₁.1 (hconj M₁ M₂ k (M₁.1 u))
            rw [M₁.2.1, M₁.2.1] at hc
            rw [hc, hinv, ← pow_mul, mul_comm]
          have hev_r : isEven M₁.1 M₂.1 (((M₂.1 * M₁.1) ^ r) u) := by
            clear hpt
            induction r with
            | zero => exact hu_even
            | succ j ih =>
              have : ((M₂.1 * M₁.1) ^ (j + 1)) u = M₂.1 (M₁.1 (((M₂.1 * M₁.1) ^ j) u)) := by
                rw [pow_succ']; rfl
              rw [this, hM2_flip, hM1_flip, not_not]; exact ih
          refine ⟨2 * r + 1, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hpow2 (M₁, M₂) r u hu_even]
          change fwd (M₁, M₂) (((M₂.1 * M₁.1) ^ r) u) = _
          simp [fwd, hev_r, ← hpt]
      rw [← hcu] at hy
      have hx_in : x ∈ comp M₁.1 M₂.1 u := by
        rw [hcu]; exact Finset.mem_union_left _ ((hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩)
      obtain ⟨kx, hkx⟩ := hreach_from_u x hx_in
      obtain ⟨ky, hky⟩ := hreach_from_u y hy
      have hord_s := orderOf_pos σ
      refine ⟨ky + kx * (orderOf σ - 1), ?_⟩
      rw [← hkx, ← Equiv.Perm.mul_apply, ← pow_add]
      have heq_pow : σ ^ (ky + kx * (orderOf σ - 1) + kx) = σ ^ ky := by
        have : ky + kx * (orderOf σ - 1) + kx = ky + orderOf σ * kx := by
          have : kx * (orderOf σ - 1) + kx = orderOf σ * kx := by
            zify [hord_s]; ring
          omega
        rw [this, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
      rw [heq_pow, hky]
  -- Now prove `toPerm` is injective!
  have hinj : Function.Injective toPerm := by
    intro p₁ p₂ hp
    have hσ : (toPerm p₁).1 = (toPerm p₂).1 := congrArg Subtype.val hp
    -- First, `comp` agrees for `p₁` and `p₂`, hence `umin` agrees!
    have hcomp_eq : ∀ x, comp p₁.1.1 p₁.2.1 x = comp p₂.1.1 p₂.2.1 x := by
      intro x; ext y
      rw [← hsigma_orbit p₁ x y, hσ, hsigma_orbit p₂ x y]
    have humin_eq : ∀ x, umin p₁.1.1 p₁.2.1 x = umin p₂.1.1 p₂.2.1 x := by
      intro x; dsimp only [umin]; congr 1; exact hcomp_eq x
    -- Second, `isEven` agrees for `p₁` and `p₂` because `isEven p x ↔ ∃ k, (σ^(2k)) (umin x) = x`!
    have heven_char : ∀ (p : MType × MType) (x : Fin m),
        isEven p.1.1 p.2.1 x ↔ ∃ k : ℕ, ((toPerm p).1 ^ (2 * k)) (umin p.1.1 p.2.1 x) = x := by
      intro p x
      set u := umin p.1.1 p.2.1 x
      have hu_even : isEven p.1.1 p.2.1 u := by
        have hu_mem : u ∈ comp p.1.1 p.2.1 x := Finset.min'_mem _ _
        dsimp only [isEven]
        rw [humin_eq_of_mem p.1 p.2 x u hu_mem]
        exact (hmem_orbitG _ _ _ _).2 ⟨0, rfl⟩
      constructor
      · intro hx
        dsimp only [isEven] at hx
        rw [hmem_orbitG] at hx
        obtain ⟨k, hk⟩ := hx
        exact ⟨k, (hpow2 p k u hu_even).trans hk⟩
      · rintro ⟨k, hk⟩
        dsimp only [isEven]
        exact (hmem_orbitG _ _ _ _).2 ⟨k, (hpow2 p k u hu_even).symm.trans hk⟩
    have heven_eq : ∀ x, isEven p₁.1.1 p₁.2.1 x ↔ isEven p₂.1.1 p₂.2.1 x := fun x => by
      rw [heven_char p₁ x, heven_char p₂ x, hσ, humin_eq x]
    -- Third, reconstruct `M₁` and `M₂` from `σ` and `isEven`!
    have hM1_eq : p₁.1 = p₂.1 := by
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : isEven p₁.1.1 p₁.2.1 x
      · have h1 : (toPerm p₁).1 x = p₁.1.1 x := by change fwd p₁ x = _; simp [fwd, hx]
        have h2 : (toPerm p₂).1 x = p₂.1.1 x := by
          change fwd p₂ x = _; simp [fwd, (heven_eq x).1 hx]
        rw [← h1, ← h2, hσ]
      · have h1 : (toPerm p₁).1.symm x = p₁.1.1 x := by
          change bwd p₁ x = _; simp [bwd, hx]
        have h2 : (toPerm p₂).1.symm x = p₂.1.1 x := by
          change bwd p₂ x = _; simp [bwd, mt (heven_eq x).2 hx]
        rw [← h1, ← h2, hσ]
    have hM2_eq : p₁.2 = p₂.2 := by
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : isEven p₁.1.1 p₁.2.1 x
      · have h1 : (toPerm p₁).1.symm x = p₁.2.1 x := by
          change bwd p₁ x = _; simp [bwd, hx]
        have h2 : (toPerm p₂).1.symm x = p₂.2.1 x := by
          change bwd p₂ x = _; simp [bwd, (heven_eq x).1 hx]
        rw [← h1, ← h2, hσ]
      · have h1 : (toPerm p₁).1 x = p₁.2.1 x := by change fwd p₁ x = _; simp [fwd, hx]
        have h2 : (toPerm p₂).1 x = p₂.2.1 x := by
          change fwd p₂ x = _; simp [fwd, mt (heven_eq x).2 hx]
        rw [← h1, ← h2, hσ]
    exact Prod.ext hM1_eq hM2_eq
  calc (Fintype.card MType) ^ 2 = Fintype.card (MType × MType) := by rw [Fintype.card_prod, sq]
    _ ≤ Fintype.card PType := Fintype.card_le_of_injective toPerm hinj

open Classical in
/-- **Alon–Friedland / Kahn–Lovász matching entropy bound:**
For any simple graph `H` on `Fin m` admitting at least one perfect matching,
`log pm(H) ≤ ∑ x : Fin m, discreteA (H.degree x)`. -/
theorem log_pm_le_sum_discreteA {m : ℕ} (H : SimpleGraph (Fin m))
    (hne : Nonempty {e : Equiv.Perm (Fin m) // IsPerfectMatching H e}) :
    Real.log (Fintype.card {e : Equiv.Perm (Fin m) // IsPerfectMatching H e} : ℝ) ≤
      ∑ x : Fin m, discreteA (H.degree x) := by
  let P : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun σ => ∀ x, H.Adj x (σ x)
  have hP_card : P.card = Fintype.card {σ : Equiv.Perm (Fin m) // ∀ x, H.Adj x (σ x)} := by
    rw [Fintype.card_subtype]
  have hpm_pos : 0 < Fintype.card {e : Equiv.Perm (Fin m) // IsPerfectMatching H e} :=
    Fintype.card_pos_iff.2 hne
  have hle_nat := card_pm_sq_le_card_adj_perm H
  have hP_ne : P.Nonempty := Finset.card_pos.1 (by rw [hP_card]; nlinarith)
  have hbm := bregman_minc H.Adj P (fun σ => by simp [P]) hP_ne
  have hlog_sq : 2 * Real.log (Fintype.card {e : Equiv.Perm (Fin m) // IsPerfectMatching H e} : ℝ) ≤
      Real.log (P.card : ℝ) := by
    have h1 : ((Fintype.card {e : Equiv.Perm (Fin m) // IsPerfectMatching H e} : ℝ) ^ 2) ≤ (P.card : ℝ) := by
      rw [hP_card]; exact_mod_cast hle_nat
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hdeg_eq : ∀ x : Fin m, (Finset.univ.filter (H.Adj x)).card = H.degree x := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  have hdeg_pos : ∀ x : Fin m, 0 < H.degree x := by
    intro x
    obtain ⟨⟨e, _, hadj⟩⟩ := hne
    rw [← hdeg_eq x]
    exact Finset.card_pos.2 ⟨e x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj x⟩⟩
  have hrhs : ∑ x : Fin m, Real.log (((Finset.univ.filter (H.Adj x)).card.factorial : ℝ)) /
      ((Finset.univ.filter (H.Adj x)).card : ℝ) =
      2 * ∑ x : Fin m, discreteA (H.degree x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdeg_eq x]
    unfold discreteA
    simp [(hdeg_pos x).ne']
    field_simp
  linarith

end StsSubsystems.BregmanMatching

end
