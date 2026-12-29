module

public import StsSubsystems.BregmanMatching
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Universal Non-Asymptotic Concave Entropy Bound for `TD(G)` (Theorem 2)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves Theorem 2 unconditionally via finite-permutation vertex exposure, the finite max-entropy
chain rule, Alon–Friedland / Brégman–Minc (`BregmanMatching.log_pm_le_sum_discreteA`), exact
9-pair disjointness, and discrete concavity (`DiscreteConcavity.discreteA_jensen`):

For every finite simple graph `G` on `Fin n` with `1 ≤ tdCount G`,
  `Real.log (tdCount G) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)`.
-/

@[expose] public section

namespace StsSubsystems.UniversalEntropy

open Finset PalomarStsSubsystems StsSubsystems.DiscreteConcavity StsSubsystems.BregmanMatching
open scoped Classical

/-! ### 1. Exact permutation counting with fixed rank and `< k` constraints -/

/-- Exact count of permutations `π : Equiv.Perm (Fin n)` with `π v = k` and `∀ i : Fin r, π (u i) < k`,
where `u : Fin r ↪ Fin n` avoids `v`: the count is `k.1.descFactorial r * (n - 1 - r).factorial`. -/
lemma card_perm_fix_lt {n r : ℕ} (v : Fin n) (u : Fin r ↪ Fin n) (hvu : ∀ i, u i ≠ v) (k : Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = k ∧ ∀ i : Fin r, π (u i) < k).card =
      k.1.descFactorial r * (n - 1 - r).factorial := by
  let U : Finset (Fin n) := insert v (Finset.univ.image u)
  have hv_not_in : v ∉ Finset.univ.image u := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hvu
  have hU_card : U.card = r + 1 := by
    dsimp only [U]
    rw [Finset.card_insert_of_notMem hv_not_in, Finset.card_image_of_injective _ u.injective,
      Finset.card_univ, Fintype.card_fin]
  have hr1 : r + 1 ≤ n := by
    have := Finset.card_le_univ U
    rw [hU_card, Fintype.card_fin] at this
    exact this
  let Klt : Finset (Fin n) := Finset.univ.filter fun y : Fin n => y < k
  have hKlt_card : Klt.card = k.1 := by
    have heq : Klt = (Finset.range k.1).attach.image (fun x => ⟨x.1, (Finset.mem_range.1 x.2).trans k.2⟩) := by
      ext y
      simp only [Klt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hy
        exact ⟨y.1, Finset.mem_range.2 hy, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Finset.mem_range.1 ha
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact Subtype.ext (congrArg Fin.val h)
  -- Biject the filtered permutations with pairs `(e : Fin r ↪ Klt, σ : (Uᶜ : Finset (Fin n)) ≃ (V_eᶜ : Finset (Fin n)))`!
  -- To keep types non-dependent, use `Sigma` over `e : Fin r ↪ Klt`, where every fiber has card `(n - 1 - r)!`!
  let Emb := Fin r ↪ {y : Fin n // y ∈ Klt}
  have hEmb_card : Fintype.card Emb = k.1.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hKlt_card]
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = k ∧ ∀ i : Fin r, π (u i) < k
  let proj : (π : Equiv.Perm (Fin n)) → (hπ : π ∈ S) → Emb := fun π hπ =>
    ⟨fun i => ⟨π (u i), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hπ).2.2 i⟩⟩,
      fun i j h => u.injective (π.injective (congrArg Subtype.val h))⟩
  -- Every fiber over `e : Emb` has exact cardinality `(n - 1 - r)!`!
  let fib : Emb → Finset (Equiv.Perm (Fin n)) := fun e =>
    Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = k ∧ ∀ i : Fin r, π (u i) = (e i).1
  have hfib_card : ∀ e : Emb, (fib e).card = (n - 1 - r).factorial := by
    intro e
    let Ve : Finset (Fin n) := insert k (Finset.univ.image fun i => (e i).1)
    have hk_not_in : k ∉ Finset.univ.image (fun i => (e i).1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hlt : (e i).1 < k := (Finset.mem_filter.1 (e i).2).2
      rw [hi] at hlt
      exact lt_irrefl _ hlt
    have he_inj : Function.Injective (fun i : Fin r => (e i).1) :=
      fun i j h => e.injective (Subtype.ext h)
    have hVe_card : Ve.card = r + 1 := by
      dsimp only [Ve]
      rw [Finset.card_insert_of_notMem hk_not_in, Finset.card_image_of_injective _ he_inj,
        Finset.card_univ, Fintype.card_fin]
    have hUcomp : (Uᶜ : Finset (Fin n)).card = n - 1 - r := by
      rw [Finset.card_compl, Fintype.card_fin, hU_card]; omega
    have hVecomp : (Veᶜ : Finset (Fin n)).card = n - 1 - r := by
      rw [Finset.card_compl, Fintype.card_fin, hVe_card]; omega
    -- Biject `{π // π ∈ fib e}` with `{x : Fin n // x ∈ Uᶜ} ≃ {y : Fin n // y ∈ Veᶜ}`!
    let bij : {π : Equiv.Perm (Fin n) // π ∈ fib e} ≃ ({x : Fin n // x ∈ Uᶜ} ≃ {y : Fin n // y ∈ Veᶜ}) :=
      { toFun := fun ⟨π, hπ⟩ =>
          have hπ' := (Finset.mem_filter.1 hπ).2
          have hmap : ∀ x : Fin n, x ∈ Uᶜ ↔ π x ∈ Veᶜ := by
            intro x
            simp only [Finset.mem_compl, U, Ve, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
              true_and]
            constructor <;> intro h
            · rintro (h1 | ⟨i, hi⟩)
              · exact h (Or.inl (π.injective (h1.trans hπ'.1.symm)))
              · exact h (Or.inr ⟨i, π.injective ((hπ'.2 i).trans hi)⟩)
            · rintro (rfl | ⟨i, rfl⟩)
              · exact h (Or.inl hπ'.1)
              · exact h (Or.inr ⟨i, (hπ'.2 i).symm⟩)
          { toFun := fun x => ⟨π x.1, (hmap x.1).1 x.2⟩
            invFun := fun y => ⟨π.symm y.1, (hmap (π.symm y.1)).2 (by rw [π.apply_symm_apply]; exact y.2)⟩
            left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
        invFun := fun τ =>
          -- Build `π : Equiv.Perm (Fin n)` agreeing with `v ↦ k`, `u i ↦ e i`, and `τ` on `Uᶜ`!
          let f : Fin n → Fin n := fun x =>
            if hx : x = v then k
            else if hxu : ∃ i, u i = x then (e hxu.choose).1
            else (τ ⟨x, by
              rw [Finset.mem_compl]; simp only [U, Finset.mem_insert, Finset.mem_image,
                Finset.mem_univ, true_and, not_or]; exact ⟨hx, hxu⟩⟩).1
          have hf_inj : Function.Injective f := by
            intro x₁ x₂ h
            dsimp only [f] at h
            by_cases hx1 : x₁ = v
            · simp only [hx1, dite_true] at h
              by_cases hx2 : x₂ = v
              · exact hx1.trans hx2.symm
              · simp only [hx2, dite_false] at h
                by_cases hxu2 : ∃ i, u i = x₂
                · simp only [hxu2, dite_true] at h
                  have hlt : (e hxu2.choose).1 < k := (Finset.mem_filter.1 (e hxu2.choose).2).2
                  rw [← h] at hlt; exact absurd hlt (lt_irrefl _)
                · simp only [hxu2, dite_false] at h
                  have hx2_c : x₂ ∈ Uᶜ := by
                    rw [Finset.mem_compl]; simp only [U, Finset.mem_insert, Finset.mem_image,
                      Finset.mem_univ, true_and, not_or]; exact ⟨hx2, hxu2⟩
                  have hmem := (τ ⟨x₂, hx2_c⟩).2
                  rw [Finset.mem_compl] at hmem
                  exact absurd (h ▸ Finset.mem_insert_self k _) hmem
            · simp only [hx1, dite_false] at h
              by_cases hxu1 : ∃ i, u i = x₁
              · simp only [hxu1, dite_true] at h
                by_cases hx2 : x₂ = v
                · simp only [hx2, dite_true] at h
                  have hlt : (e hxu1.choose).1 < k := (Finset.mem_filter.1 (e hxu1.choose).2).2
                  rw [h] at hlt; exact absurd hlt (lt_irrefl _)
                · simp only [hx2, dite_false] at h
                  by_cases hxu2 : ∃ i, u i = x₂
                  · simp only [hxu2, dite_true] at h
                    have hi := e.injective (Subtype.ext h)
                    rw [← hxu1.choose_spec, ← hxu2.choose_spec, hi]
                  · simp only [hxu2, dite_false] at h
                    have hx2_c : x₂ ∈ Uᶜ := by
                      rw [Finset.mem_compl]; simp only [U, Finset.mem_insert, Finset.mem_image,
                        Finset.mem_univ, true_and, not_or]; exact ⟨hx2, hxu2⟩
                    have hmem := (τ ⟨x₂, hx2_c⟩).2
                    rw [Finset.mem_compl] at hmem
                    exact absurd (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hmem
              · simp only [hxu1, dite_false] at h
                have hx1_c : x₁ ∈ Uᶜ := by
                  rw [Finset.mem_compl]; simp only [U, Finset.mem_insert, Finset.mem_image,
                    Finset.mem_univ, true_and, not_or]; exact ⟨hx1, hxu1⟩
                by_cases hx2 : x₂ = v
                · simp only [hx2, dite_true] at h
                  have hmem := (τ ⟨x₁, hx1_c⟩).2
                  rw [Finset.mem_compl] at hmem
                  exact absurd (h.symm ▸ Finset.mem_insert_self k _) hmem
                · simp only [hx2, dite_false] at h
                  by_cases hxu2 : ∃ i, u i = x₂
                  · simp only [hxu2, dite_true] at h
                    have hmem := (τ ⟨x₁, hx1_c⟩).2
                    rw [Finset.mem_compl] at hmem
                    exact absurd (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hmem
                  · simp only [hxu2, dite_false] at h
                    exact congrArg Subtype.val (τ.injective (Subtype.ext h))
          let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
          ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            refine ⟨by simp [π, f], fun i => ?_⟩
            change f (u i) = (e i).1
            dsimp only [f]
            simp only [hvu i, dite_false, exists_apply_eq_apply, dite_true]
            have hi : (Exists.choose (⟨i, rfl⟩ : ∃ j, u j = u i)) = i :=
              u.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, u j = u i))
            rw [hi]⟩⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; apply Equiv.ext; intro x
          have hπ' := (Finset.mem_filter.1 hπ).2
          change (if hx : x = v then k else if hxu : ∃ i, u i = x then (e hxu.choose).1 else π x) = π x
          split_ifs with hx hxu
          · rw [hx, hπ'.1]
          · have h1 := hπ'.2 hxu.choose
            rw [hxu.choose_spec] at h1
            exact h1.symm
          · rfl
        right_inv := fun τ => by
          apply Equiv.ext; intro ⟨x, hx⟩; apply Subtype.ext
          rw [Finset.mem_compl] at hx
          simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hx
          change (if hx1 : x = v then k else if hxu : ∃ i, u i = x then (e hxu.choose).1 else (τ ⟨x, _⟩).1) = (τ ⟨x, _⟩).1
          simp only [hx.1, hx.2, dite_false] }
    have hcard_eq : (fib e).card = Fintype.card ({x : Fin n // x ∈ Uᶜ} ≃ {y : Fin n // y ∈ Veᶜ}) :=
      (Fintype.card_coe (fib e)).symm.trans (Fintype.card_congr bij)
    rw [hcard_eq]
    have heq_equiv : ({x : Fin n // x ∈ Uᶜ} ≃ {y : Fin n // y ∈ Veᶜ}) ≃ Equiv.Perm (Fin (n - 1 - r)) :=
      Equiv.equivCongr
        ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcomp])))
        ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hVecomp])))
    rw [Fintype.card_congr heq_equiv, Fintype.card_perm, Fintype.card_fin]
  -- Now partition `S` into the disjoint fibers `fib e` over `e : Emb`!
  have hS_eq : S = (Finset.univ : Finset Emb).biUnion fib := by
    ext π
    simp only [S, fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩
      refine ⟨⟨fun i => ⟨π (u i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt i⟩⟩,
        fun i j h => u.injective (π.injective (congrArg Subtype.val h))⟩, hv, fun _ => rfl⟩
    · rintro ⟨e, hv, he⟩
      refine ⟨hv, fun i => ?_⟩
      rw [he i]
      exact (Finset.mem_filter.1 (e i).2).2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Emb) fib := by
    intro e₁ _ e₂ _ hne
    exact Finset.disjoint_left.2 fun π h₁ h₂ => by
      have h1 := (Finset.mem_filter.1 h₁).2.2
      have h2 := (Finset.mem_filter.1 h₂).2.2
      apply hne
      apply Function.Embedding.ext; intro i
      exact Subtype.ext ((h1 i).symm.trans (h2 i))
  change S.card = _
  rw [hS_eq, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl (fun e _ => hfib_card e), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hEmb_card]

/-! ### 2. Mate function and exact 9-pair disjointness -/

section Mate

variable {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangleDecomp G)

lemma exists_mate {u v : Fin n} (huv : G.Adj u v) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ ∃ b ∈ T.1, u ∈ b ∧ v ∈ b ∧ w ∈ b := by
  obtain ⟨b, ⟨hb, hu, hv⟩, _⟩ := T.2.2.2 u v huv
  have hne : u ≠ v := G.ne_of_adj huv
  have hcard : b.card = 3 := T.2.1 b hb
  have hcard' : ((b.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hv⟩),
      Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((b.erase u).erase v).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  exact ⟨w, hw.2.1, hw.1, b, hb, hu, hv, hw.2.2⟩

/-- The unique third vertex `m_T(u, v)` of the triangle of `T` containing the edge `uv` (or `u` if not adjacent). -/
noncomputable def mate (u v : Fin n) : Fin n :=
  if h : G.Adj u v then (exists_mate T h).choose else u

lemma mate_spec {u v : Fin n} (huv : G.Adj u v) :
    mate T u v ≠ u ∧ mate T u v ≠ v ∧ ∃ b ∈ T.1, u ∈ b ∧ v ∈ b ∧ mate T u v ∈ b := by
  simp only [mate, huv, dite_true]; exact (exists_mate T huv).choose_spec

lemma mate_block_eq {u v : Fin n} (huv : G.Adj u v) :
    ({u, v, mate T u v} : Finset (Fin n)) ∈ T.1 := by
  obtain ⟨hne1, hne2, b, hb, hu, hv, hw⟩ := mate_spec T huv
  have hne : u ≠ v := G.ne_of_adj huv
  have hsub : ({u, v, mate T u v} : Finset (Fin n)) ⊆ b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({u, v, mate T u v} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hne1.symm]),
      Finset.card_insert_of_notMem (by simp [hne2.symm]), Finset.card_singleton]
  have hbe : ({u, v, mate T u v} : Finset (Fin n)) = b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [T.2.1 b hb, hcard])
  rwa [hbe]

lemma mate_eq_of_block {u v w : Fin n} {b : Finset (Fin n)} (hb : b ∈ T.1)
    (hu : u ∈ b) (hv : v ∈ b) (hw : w ∈ b) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    mate T u v = w := by
  have hadj : G.Adj u v := T.2.2.1 b hb u hu v hv huv
  obtain ⟨hne1, hne2, b', hb', hu', hv', hw'⟩ := mate_spec T hadj
  have hbeq : b' = b := (T.2.2.2 u v hadj).unique ⟨hb', hu', hv'⟩ ⟨hb, hu, hv⟩
  rw [hbeq] at hw'
  have hsub : ({u, v, w} : Finset (Fin n)) ⊆ b := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have hbe : ({u, v, w} : Finset (Fin n)) = b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [T.2.1 b hb, hcard])
  rw [← hbe] at hw'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
  rcases hw' with h | h | h
  · exact absurd h hne1
  · exact absurd h hne2
  · exact h

lemma mate_adj_left {u v : Fin n} (huv : G.Adj u v) : G.Adj u (mate T u v) := by
  have hb := mate_block_eq T huv
  exact T.2.2.1 _ hb u (by simp) (mate T u v) (by simp) (mate_spec T huv).1.symm

lemma mate_adj_right {u v : Fin n} (huv : G.Adj u v) : G.Adj v (mate T u v) := by
  have hb := mate_block_eq T huv
  exact T.2.2.1 _ hb v (by simp) (mate T u v) (by simp) (mate_spec T huv).2.1.symm

lemma mate_symm {u v : Fin n} (huv : G.Adj u v) : mate T u v = mate T v u := by
  have hb := mate_block_eq T huv
  obtain ⟨hne1, hne2, _⟩ := mate_spec T huv
  exact (mate_eq_of_block T hb (by simp) (by simp) (by simp) (G.ne_of_adj huv).symm hne2.symm hne1.symm).symm

lemma mate_mate_left {u v : Fin n} (huv : G.Adj u v) : mate T u (mate T u v) = v := by
  have hb := mate_block_eq T huv
  obtain ⟨hne1, hne2, _⟩ := mate_spec T huv
  exact mate_eq_of_block T hb (by simp) (by simp) (by simp) hne1.symm (G.ne_of_adj huv) hne2

/-- **Exact 9-pair disjointness:** For any edge `vx` of `G` and any common neighbor `y` of `v, x`
with `y ≠ mate T v x`, the 6 vertices `(v, x, mate T v x, y, mate T v y, mate T x y)` are pairwise distinct! -/
lemma six_distinct_of_non_mate {v x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : G.Adj x y) (hy : y ≠ mate T v x) :
    Function.Injective ![v, x, mate T v x, y, mate T v y, mate T x y] := by
  set mvx := mate T v x
  set mvy := mate T v y
  set mxy := mate T x y
  have h1 : v ≠ x := G.ne_of_adj hvx
  have h2 : v ≠ mvx := (mate_spec T hvx).1.symm
  have h3 : v ≠ y := G.ne_of_adj hvy
  have h4 : v ≠ mvy := (mate_spec T hvy).1.symm
  have h5 : v ≠ mxy := fun h => by
    have hb := mate_block_eq T hxy
    have h' : v = mate T x y := h
    rw [← h'] at hb
    have hm := mate_eq_of_block T hb (by simp) (by simp) (by simp) h1 h3 (G.ne_of_adj hxy)
    exact hy hm.symm
  have h6 : x ≠ mvx := (mate_spec T hvx).2.1.symm
  have h7 : x ≠ y := G.ne_of_adj hxy
  have h8 : x ≠ mvy := fun h => by
    have hb := mate_block_eq T hvy
    have h' : x = mate T v y := h
    rw [← h'] at hb
    have hm := mate_eq_of_block T hb (by simp) (by simp) (by simp) h1 h3 (G.ne_of_adj hxy)
    exact hy hm.symm
  have h9 : x ≠ mxy := (mate_spec T hxy).1.symm
  have h10 : mvx ≠ y := hy.symm
  have h11 : mvx ≠ mvy := fun h => by
    have hb1 := mate_block_eq T hvx
    have hb2 := mate_block_eq T hvy
    have h' : mate T v x = mate T v y := h
    rw [← h'] at hb2
    have huniq := (T.2.2.2 v mvx (mate_adj_left T hvx)).unique
      ⟨hb1, by simp, by simp [mvx]⟩ ⟨hb2, by simp, by simp [mvx]⟩
    have hyin : y ∈ ({v, x, mvx} : Finset (Fin n)) := huniq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyin
    rcases hyin with rfl | rfl | rfl
    · exact h3 rfl
    · exact h7 rfl
    · exact hy rfl
  have h12 : mvx ≠ mxy := fun h => by
    have hb1 := mate_block_eq T hvx
    have hb2 := mate_block_eq T hxy
    have h' : mate T v x = mate T x y := h
    rw [← h'] at hb2
    have huniq := (T.2.2.2 x mvx (mate_adj_right T hvx)).unique
      ⟨hb1, by simp, by simp [mvx]⟩ ⟨hb2, by simp, by simp [mvx]⟩
    have hyin : y ∈ ({v, x, mvx} : Finset (Fin n)) := huniq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyin
    rcases hyin with rfl | rfl | rfl
    · exact h3 rfl
    · exact h7 rfl
    · exact hy rfl
  have h13 : y ≠ mvy := (mate_spec T hvy).2.1.symm
  have h14 : y ≠ mxy := (mate_spec T hxy).2.1.symm
  have h15 : mvy ≠ mxy := fun h => by
    have hb1 := mate_block_eq T hvy
    have hb2 := mate_block_eq T hxy
    have h' : mate T v y = mate T x y := h
    rw [← h'] at hb2
    have huniq := (T.2.2.2 y mvy (mate_adj_right T hvy)).unique
      ⟨hb1, by simp, by simp [mvy]⟩ ⟨hb2, by simp, by simp [mvy]⟩
    have hvin : v ∈ ({x, y, mvy} : Finset (Fin n)) := huniq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvin
    rcases hvin with h' | h' | h'
    · exact h1 h'
    · exact h3 h'
    · exact h4 h'
  let f6 : Fin 6 → Fin n := ![v, x, mvx, y, mvy, mxy]
  change Function.Injective f6
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [f6] at hij ⊢ <;>
    first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

end Mate

/-! ### 3. Vertex exposure and Theorem 2 -/

/-- For a decomposition `T`, vertex ordering `π`, and vertex `v`, `maxBlocks T π v` is the set of
blocks of `T` whose maximum-rank vertex under `π` is `v`. -/
noncomputable def maxBlocks {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangleDecomp G)
    (π : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Finset (Fin n)) :=
  T.1.filter fun b => v ∈ b ∧ ∀ z ∈ b, π z ≤ π v

/-- The set `I_v(T, π)` of neighbors `x` of `v` whose triangle `{v, x, m(v, x)}` has max vertex `v`. -/
noncomputable def exposedNbrs {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangleDecomp G)
    (π : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => G.Adj v x ∧ π x < π v ∧ π (mate T v x) < π v

/-- The residual graph `H_v(T, π)` on the vertex set `I_v(T, π)`. -/
def residualGraph {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangleDecomp G)
    (π : Equiv.Perm (Fin n)) (v : Fin n) : SimpleGraph {x : Fin n // x ∈ exposedNbrs T π v} where
  Adj x y := G.Adj x.1 y.1 ∧ π (mate T x.1 y.1) ≤ π v
  symm := ⟨fun _ _ ⟨hadj, hle⟩ => ⟨hadj.symm, by rw [mate_symm T hadj.symm]; exact hle⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ => G.ne_of_adj hadj rfl⟩

/-- Non-dependent wrapper for the degree of `x` in `residualGraph T π v` (0 if `x ∉ exposedNbrs`). -/
noncomputable def degResidual {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangleDecomp G)
    (π : Equiv.Perm (Fin n)) (v x : Fin n) : ℕ :=
  if h : x ∈ exposedNbrs T π v then (residualGraph T π v).degree ⟨x, h⟩ else 0

/-- **Theorem 2 (Universal Non-Asymptotic Concave Entropy Bound):**
For every finite simple graph `G` on `Fin n` admitting at least one triangle decomposition
(`1 ≤ tdCount G`),
  `log (tdCount G) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)`. -/
theorem universal_entropy_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hne : 1 ≤ tdCount G) :
    Real.log (tdCount G : ℝ) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) := by
  have hS_ne : (Finset.univ : Finset (TriangleDecomp G)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.1 (by unfold tdCount at hne; omega)
  have htd_pos : (0 : ℝ) < (tdCount G : ℝ) := by exact_mod_cast hne
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  -- Step 1 & 2: For every fixed permutation `π : Equiv.Perm (Fin n)`, apply `log_card_le_avg_sum_log_branch`
  -- exposing vertices in DECREASING rank order `v_j := π.symm ⟨n - 1 - j, ...⟩`, and bound each
  -- branching factor by `pm(H_v) ≤ exp(∑_{x ∈ I_v} discreteA (deg_{H_v}(x)))`!
  have hper_pi : ∀ π : Equiv.Perm (Fin n),
      Real.log (tdCount G : ℝ) ≤
      (∑ T : TriangleDecomp G, ∑ v : Fin n,
        ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x)) / (tdCount G : ℝ) := by
    intro π
    -- Expose `v_j := π.symm ⟨n - 1 - j.1, by omega⟩` at step `j : Fin n`.
    let vert : Fin n → Fin n := fun j => π.symm ⟨n - 1 - j.1, by omega⟩
    have hvert_rank : ∀ j : Fin n, (π (vert j)).1 = n - 1 - j.1 := fun j => by
      dsimp only [vert]; rw [Equiv.apply_symm_apply]
    have hvert_bij : Function.Bijective vert := by
      refine (Finite.injective_iff_bijective).1 fun j₁ j₂ h => ?_
      have := congrArg (fun z => (π z).1) h
      simp only [hvert_rank] at this
      exact Fin.ext (by omega)
    let f : (j : Fin n) → TriangleDecomp G → Finset (Finset (Fin n)) :=
      fun j T => maxBlocks T π (vert j)
    -- Every `T` is uniquely determined by `(f j T)_{j : Fin n}`!
    have hinj : ∀ T₁ ∈ (Finset.univ : Finset (TriangleDecomp G)),
        ∀ T₂ ∈ (Finset.univ : Finset (TriangleDecomp G)),
        (∀ j, f j T₁ = f j T₂) → T₁ = T₂ := by
      intro T₁ _ T₂ _ h
      have hsub : ∀ A B : TriangleDecomp G, (∀ j, f j A = f j B) → A.1 ⊆ B.1 := by
        intro A B hab b hb
        have hbne : b.Nonempty := Finset.card_pos.1 (by rw [A.2.1 b hb]; omega)
        obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image b (fun z => π z) hbne
        obtain ⟨j, rfl⟩ := hvert_bij.2 v
        have hmem : b ∈ f j A := Finset.mem_filter.2 ⟨hb, hv, hvmax⟩
        rw [hab j] at hmem
        exact (Finset.mem_filter.1 hmem).1
      exact Subtype.ext (Finset.Subset.antisymm (hsub T₁ T₂ h) (hsub T₂ T₁ fun j => (h j).symm))
    -- Prefix determines `exposedNbrs T π (vert j)` and `residualGraph T π (vert j)`!
    have hprefix_covered : ∀ (j : Fin n) (T : TriangleDecomp G) (a b : Fin n),
        G.Adj a b → (π a ≤ π (vert j) ∧ π b ≤ π (vert j) ∧ π (mate T a b) ≤ π (vert j) ↔
          π a ≤ π (vert j) ∧ π b ≤ π (vert j) ∧ ∀ i : Fin n, i.1 < j.1 →
            ∀ bl ∈ f i T, ¬(a ∈ bl ∧ b ∈ bl)) := by
      intro j T a b hab
      refine and_congr_right fun ha => and_congr_right fun hb => ?_
      have hblk := mate_block_eq T hab
      constructor
      · intro hle i hi bl hbl ⟨hab1, hab2⟩
        have hblT := (Finset.mem_filter.1 hbl).1
        have hblv := (Finset.mem_filter.1 hbl).2.1
        have hbeq : bl = {a, b, mate T a b} :=
          (T.2.2.2 a b hab).unique ⟨hblT, hab1, hab2⟩ ⟨hblk, by simp, by simp⟩
        rw [hbeq] at hblv
        have hgt : π (vert j) < π (vert i) := by
          change (π (vert j)).1 < (π (vert i)).1
          rw [hvert_rank j, hvert_rank i]; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hblv
        rcases hblv with h | h | h
        · rw [h] at hgt; exact not_le_of_gt hgt ha
        · rw [h] at hgt; exact not_le_of_gt hgt hb
        · rw [h] at hgt; exact not_le_of_gt hgt hle
      · intro hnot
        by_contra hgt
        push Not at hgt
        have hrank_gt : (π (vert j)).1 < (π (mate T a b)).1 := hgt
        let i : Fin n := ⟨n - 1 - (π (mate T a b)).1, by omega⟩
        have hi_lt : i.1 < j.1 := by
          have := hvert_rank j; dsimp only [i]; omega
        have hvi : vert i = mate T a b := by
          apply π.injective; apply Fin.ext
          rw [hvert_rank i]; dsimp only [i]; omega
        have hmem : {a, b, mate T a b} ∈ f i T := by
          refine Finset.mem_filter.2 ⟨hblk, by rw [hvi]; simp, fun z hz => ?_⟩
          rw [hvi]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha.trans hgt.le
          · exact hb.trans hgt.le
          · exact le_rfl
        exact hnot i hi_lt _ hmem ⟨by simp, by simp⟩
    have hexp_eq : ∀ (j : Fin n) (T T' : TriangleDecomp G),
        (∀ i : Fin n, i.1 < j.1 → f i T' = f i T) →
        exposedNbrs T' π (vert j) = exposedNbrs T π (vert j) := by
      intro j T T' hpre
      ext x
      simp only [exposedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hxv => ?_
      have hne_m : ∀ A : TriangleDecomp G, mate A (vert j) x ≠ vert j := fun A => (mate_spec A hxv).1
      have hlt_iff : ∀ A : TriangleDecomp G, π (mate A (vert j) x) < π (vert j) ↔
          π (mate A (vert j) x) ≤ π (vert j) := fun A =>
        ⟨le_of_lt, fun h => lt_of_le_of_ne h (π.injective.ne (hne_m A))⟩
      rw [hlt_iff T', hlt_iff T]
      have h1 := hprefix_covered j T' (vert j) x hxv
      have h2 := hprefix_covered j T (vert j) x hxv
      constructor <;> rintro ⟨hxlt, hmle⟩
      · have hcov := h1.1 ⟨le_rfl, hxlt.le, hmle⟩
        have hcov' : π (vert j) ≤ π (vert j) ∧ π x ≤ π (vert j) ∧
            ∀ i : Fin n, i.1 < j.1 → ∀ bl ∈ f i T, ¬(vert j ∈ bl ∧ x ∈ bl) :=
          ⟨le_rfl, hxlt.le, fun i hi => by rw [← hpre i hi]; exact hcov.2.2 i hi⟩
        exact ⟨hxlt, (h2.2 hcov').2.2⟩
      · have hcov := h2.1 ⟨le_rfl, hxlt.le, hmle⟩
        have hcov' : π (vert j) ≤ π (vert j) ∧ π x ≤ π (vert j) ∧
            ∀ i : Fin n, i.1 < j.1 → ∀ bl ∈ f i T', ¬(vert j ∈ bl ∧ x ∈ bl) :=
          ⟨le_rfl, hxlt.le, fun i hi => by rw [hpre i hi]; exact hcov.2.2 i hi⟩
        exact ⟨hxlt, (h1.2 hcov').2.2⟩
    -- Define the branching bound `N j T := pm(residualGraph T π (vert j))` (transferred to `Fin _`)!
    let pmCard : (j : Fin n) → TriangleDecomp G → ℕ := fun j T =>
      Fintype.card {e : Equiv.Perm (Fin (exposedNbrs T π (vert j)).card) //
        IsPerfectMatching
          ((residualGraph T π (vert j)).map (Fintype.equivFinOfCardEq (Fintype.card_coe _)).toEmbedding) e}
    -- Show `pmCard j T' = pmCard j T` whenever `T'` and `T` agree on the prefix!
    have hN_const : ∀ (j : Fin n) (T T' : TriangleDecomp G),
        T ∈ (Finset.univ : Finset (TriangleDecomp G)) → T' ∈ (Finset.univ : Finset (TriangleDecomp G)) →
        (∀ i : Fin n, i.1 < j.1 → f i T' = f i T) → pmCard j T' = pmCard j T := by
      intro j T T' _ _ hpre
      have heI : exposedNbrs T' π (vert j) = exposedNbrs T π (vert j) := hexp_eq j T T' hpre
      -- Also `residualGraph T' π (vert j)` has the same adjacency relation on `exposedNbrs`!
      have hadj_eq : ∀ x y : Fin n, x ∈ exposedNbrs T π (vert j) → y ∈ exposedNbrs T π (vert j) →
          ((G.Adj x y ∧ π (mate T' x y) ≤ π (vert j)) ↔ (G.Adj x y ∧ π (mate T x y) ≤ π (vert j))) := by
        intro x y hx hy
        have hxlt : π x < π (vert j) := (Finset.mem_filter.1 hx).2.2.1
        have hylt : π y < π (vert j) := (Finset.mem_filter.1 hy).2.2.1
        refine and_congr_right fun hxy => ?_
        have h1 := hprefix_covered j T' x y hxy
        have h2 := hprefix_covered j T x y hxy
        constructor <;> intro hm
        · have hc := (h1.1 ⟨hxlt.le, hylt.le, hm⟩).2.2
          exact (h2.2 ⟨hxlt.le, hylt.le, fun i hi => by rw [← hpre i hi]; exact hc i hi⟩).2.2
        · have hc := (h2.1 ⟨hxlt.le, hylt.le, hm⟩).2.2
          exact (h1.2 ⟨hxlt.le, hylt.le, fun i hi => by rw [hpre i hi]; exact hc i hi⟩).2.2
      -- Build an explicit graph isomorphism between the two `residualGraph`s!
      let iso : {x // x ∈ exposedNbrs T' π (vert j)} ≃ {x // x ∈ exposedNbrs T π (vert j)} :=
        Equiv.subtypeEquivRight fun x => by rw [heI]
      let e1 := Fintype.equivFinOfCardEq (Fintype.card_coe (exposedNbrs T' π (vert j)))
      let e2 := Fintype.equivFinOfCardEq (Fintype.card_coe (exposedNbrs T π (vert j)))
      let φ : Fin (exposedNbrs T' π (vert j)).card ≃ Fin (exposedNbrs T π (vert j)).card :=
        e1.symm.trans (iso.trans e2)
      have hφ_adj : ∀ a b,
          ((residualGraph T' π (vert j)).map e1.toEmbedding).Adj a b ↔
          ((residualGraph T π (vert j)).map e2.toEmbedding).Adj (φ a) (φ b) := by
        intro a b
        simp only [Equiv.coe_toEmbedding, φ, Equiv.trans_apply]
        constructor
        · rintro ⟨hab, x, y, hxy, hx, hy⟩
          refine ⟨φ.injective.ne hab, iso x, iso y, ?_,
            by rw [← hx, e1.symm_apply_apply], by rw [← hy, e1.symm_apply_apply]⟩
          exact (hadj_eq x.1 y.1 (heI ▸ x.2) (heI ▸ y.2)).1 hxy
        · rintro ⟨hab, x, y, hxy, h1, h2⟩
          have hx' : e1.symm a = iso.symm x := iso.injective (by
            have := e2.injective h1; simpa using this.symm)
          have hy' : e1.symm b = iso.symm y := iso.injective (by
            have := e2.injective h2; simpa using this.symm)
          refine ⟨fun h => hab (by rw [h]), e1.symm a, e1.symm b, ?_, e1.apply_symm_apply a, e1.apply_symm_apply b⟩
          change G.Adj (e1.symm a).1 (e1.symm b).1 ∧ π (mate T' (e1.symm a).1 (e1.symm b).1) ≤ π (vert j)
          have h1v : (e1.symm a).1 = x.1 := by rw [hx']; rfl
          have h2v : (e1.symm b).1 = y.1 := by rw [hy']; rfl
          rw [h1v, h2v]
          exact (hadj_eq x.1 y.1 x.2 y.2).2 hxy
      exact Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ => ⟨φ.symm.trans (p.trans φ),
            ⟨fun x => by simp [hp.1], fun x => by
              have h := (hφ_adj (φ.symm x) (p (φ.symm x))).1 (hp.2 (φ.symm x))
              simpa using h⟩⟩
          invFun := fun ⟨p, hp⟩ => ⟨φ.trans (p.trans φ.symm),
            ⟨fun x => by simp [hp.1], fun x => by
              have h := (hφ_adj x (φ.symm (p (φ x)))).2 (by simpa using hp.2 (φ x))
              simpa using h⟩⟩
          left_inv := fun ⟨p, _⟩ => by apply Subtype.ext; ext x; simp
          right_inv := fun ⟨p, _⟩ => by apply Subtype.ext; ext x; simp }
    -- Show every `T'` in the prefix fiber maps `f j T'` injectively to a perfect matching of `residualGraph T π (vert j)`!
    have hN_bound : ∀ (j : Fin n) (T : TriangleDecomp G), T ∈ (Finset.univ : Finset (TriangleDecomp G)) →
        ((Finset.univ.filter fun T' : TriangleDecomp G =>
          ∀ i : Fin n, i.1 < j.1 → f i T' = f i T).image (f j)).card ≤ pmCard j T := by
      intro j T _
      set v := vert j
      let e := Fintype.equivFinOfCardEq (Fintype.card_coe (exposedNbrs T π v))
      let H := (residualGraph T π v).map e.toEmbedding
      -- Map each `B ∈ image (f j) fiber` to the perfect matching of `H` induced by `B`!
      -- For every `T'` in the fiber, `exposedNbrs T' π v = exposedNbrs T π v` and `x ↦ mate T' v x`
      -- is a perfect matching of `residualGraph T π v` that uniquely determines `f j T'`!
      have hpm_of_mem : ∀ T' : TriangleDecomp G, (∀ i : Fin n, i.1 < j.1 → f i T' = f i T) →
          ∃ m : {p : Equiv.Perm (Fin (exposedNbrs T π v).card) // IsPerfectMatching H p},
            ∀ x : {x // x ∈ exposedNbrs T π v},
              (e.symm (m.1 (e x))).1 = mate T' v x.1 := by
        intro T' hpre
        have heI : exposedNbrs T' π v = exposedNbrs T π v := hexp_eq j T T' hpre
        have hmate_in : ∀ x : {x // x ∈ exposedNbrs T π v}, mate T' v x.1 ∈ exposedNbrs T π v := by
          intro x
          have hx' : x.1 ∈ exposedNbrs T' π v := heI.symm ▸ x.2
          have hx'' := (Finset.mem_filter.1 hx').2
          have hm' : mate T' v x.1 ∈ exposedNbrs T' π v := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T' hx''.1, hx''.2.2, ?_⟩
            rw [mate_mate_left T' hx''.1]
            exact hx''.2.1
          rw [heI] at hm'
          exact hm'
        have hx_adj : ∀ x : {x // x ∈ exposedNbrs T π v}, G.Adj v x.1 := fun x => by
          have hx' : x.1 ∈ exposedNbrs T' π v := heI.symm ▸ x.2
          exact (Finset.mem_filter.1 hx').2.1
        let inv_I : Equiv.Perm {x // x ∈ exposedNbrs T π v} :=
          { toFun := fun x => ⟨mate T' v x.1, hmate_in x⟩
            invFun := fun x => ⟨mate T' v x.1, hmate_in x⟩
            left_inv := fun x => Subtype.ext (mate_mate_left T' (hx_adj x))
            right_inv := fun x => Subtype.ext (mate_mate_left T' (hx_adj x)) }
        let p : Equiv.Perm (Fin (exposedNbrs T π v).card) := e.symm.trans (inv_I.trans e)
        have hp_pm : IsPerfectMatching H p := by
          refine ⟨fun a => by simp [p, inv_I, mate_mate_left T' (hx_adj (e.symm a))],
            fun a => ?_⟩
          have hx' : (e.symm a).1 ∈ exposedNbrs T' π v := heI.symm ▸ (e.symm a).2
          have hx'' := (Finset.mem_filter.1 hx').2
          have hadj : G.Adj (e.symm a).1 (mate T' v (e.symm a).1) := mate_adj_right T' hx''.1
          have hne_ap : a ≠ p a := fun h => by
            have h1 := congrArg (fun z => (e.symm z).1) h
            simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply, inv_I, Equiv.coe_fn_mk] at h1
            exact G.ne_of_adj hadj h1
          simp only [H, Equiv.coe_toEmbedding]
          refine ⟨hne_ap, e.symm a, inv_I (e.symm a), ?_, e.apply_symm_apply a, by simp [p]⟩
          refine ⟨hadj, ?_⟩
          have h1 := hprefix_covered j T' (e.symm a).1 (mate T' v (e.symm a).1) hadj
          have h2 := hprefix_covered j T (e.symm a).1 (mate T' v (e.symm a).1) hadj
          have hmt' : mate T' (e.symm a).1 (mate T' v (e.symm a).1) = v := by
            have hblk := mate_block_eq T' hx''.1
            obtain ⟨hne1, hne2, _⟩ := mate_spec T' hx''.1
            exact mate_eq_of_block T' hblk (by simp) (by simp) (by simp) hne2.symm (G.ne_of_adj hx''.1).symm hne1
          have hcov' := (h1.1 ⟨hx''.2.1.le, hx''.2.2.le, by rw [hmt']⟩).2.2
          exact (h2.2 ⟨hx''.2.1.le, hx''.2.2.le, fun i hi => by rw [← hpre i hi]; exact hcov' i hi⟩).2.2
        exact ⟨⟨p, hp_pm⟩, fun x => by simp [p, inv_I]⟩
      -- Every `B ∈ image (f j) fiber` is uniquely recovered from `m` as `{{v, x, m x} | x ∈ I_v}`!
      let F := Finset.univ.filter fun T' : TriangleDecomp G => ∀ i : Fin n, i.1 < j.1 → f i T' = f i T
      have hinj_map : ∀ B ∈ F.image (f j),
          ∃ m : {p : Equiv.Perm (Fin (exposedNbrs T π v).card) // IsPerfectMatching H p},
            B = (exposedNbrs T π v).attach.image fun x => ({v, x.1, (e.symm (m.1 (e x))).1} : Finset (Fin n)) := by
        intro B hB
        rcases Finset.mem_image.1 hB with ⟨T', hT', rfl⟩
        have hpre := (Finset.mem_filter.1 hT').2
        obtain ⟨m, hm⟩ := hpm_of_mem T' hpre
        refine ⟨m, ?_⟩
        have heI := hexp_eq j T T' hpre
        ext bl
        simp only [f, maxBlocks, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨hbl, hvbl, hmax⟩
          have hcard2 : (bl.erase v).card = 2 := by
            rw [Finset.card_erase_of_mem hvbl, T'.2.1 bl hbl]
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (bl.erase v).card)
          rw [Finset.mem_erase] at hx
          have hxv : G.Adj v x := T'.2.2.1 bl hbl v hvbl x hx.2 hx.1.symm
          have hbl_eq : bl = {v, x, mate T' v x} :=
            (T'.2.2.2 v x hxv).unique ⟨hbl, hvbl, hx.2⟩ ⟨mate_block_eq T' hxv, by simp, by simp⟩
          have hx_in : x ∈ exposedNbrs T π v := by
            rw [← heI]
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hxv,
              lt_of_le_of_ne (hmax x hx.2) (π.injective.ne hx.1),
              lt_of_le_of_ne (hmax (mate T' v x) (hbl_eq ▸ by simp)) (π.injective.ne (mate_spec T' hxv).1)⟩
          refine ⟨x, hx_in, ?_⟩
          rw [hm ⟨x, hx_in⟩, hbl_eq]
        · rintro ⟨x, hx_in, rfl⟩
          rw [hm ⟨x, hx_in⟩]
          have heI' : exposedNbrs T' π v = exposedNbrs T π v := heI
          have hx' := (Finset.mem_filter.1 (heI'.symm ▸ hx_in)).2
          refine ⟨mate_block_eq T' hx'.1, by simp [v], fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact le_rfl
          · exact hx'.2.1.le
          · exact hx'.2.2.le
      let g : {p : Equiv.Perm (Fin (exposedNbrs T π v).card) // IsPerfectMatching H p} → Finset (Finset (Fin n)) :=
        fun m => (exposedNbrs T π v).attach.image fun x => ({v, x.1, (e.symm (m.1 (e x))).1} : Finset (Fin n))
      have hsub_im : F.image (f j) ⊆ (Finset.univ : Finset _).image g := by
        intro B hB
        obtain ⟨m, rfl⟩ := hinj_map B hB
        exact Finset.mem_image_of_mem g (Finset.mem_univ m)
      exact (Finset.card_le_card hsub_im).trans (Finset.card_image_le.trans (by simp [pmCard, H, e, v]))
    -- Apply `log_card_le_avg_sum_log_branch`!
    have hchain := log_card_le_avg_sum_log_branch (Finset.univ : Finset (TriangleDecomp G)) hS_ne
      f hinj pmCard hN_const hN_bound
    have hcard_univ : (Finset.univ : Finset (TriangleDecomp G)).card = tdCount G := rfl
    rw [hcard_univ] at hchain
    refine hchain.trans ?_
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => ?_) htd_pos.le
    -- Reindex `j : Fin n` by `v = vert j`, and bound `log (pmCard j T)` by `∑ x ∈ I_v, discreteA (deg_{H_v}(x))`!
    rw [← Fintype.sum_equiv (Equiv.ofBijective vert hvert_bij)
      (fun j => ∑ x ∈ exposedNbrs T π (vert j), discreteA (degResidual T π (vert j) x))
      (fun v => ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x))
      (fun _ => rfl)]
    refine Finset.sum_le_sum fun j _ => ?_
    set v := vert j
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe (exposedNbrs T π v))
    let H := (residualGraph T π v).map e.toEmbedding
    -- Show `H` has at least one perfect matching (the planted matching from `T` itself)!
    have hne_pm : Nonempty {p : Equiv.Perm (Fin (exposedNbrs T π v).card) // IsPerfectMatching H p} := by
      have hmate_in : ∀ x : {x // x ∈ exposedNbrs T π v}, mate T v x.1 ∈ exposedNbrs T π v := by
        intro x
        have hx := (Finset.mem_filter.1 x.2).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T hx.1, hx.2.2, ?_⟩
        rw [mate_mate_left T hx.1]; exact hx.2.1
      let inv_I : Equiv.Perm {x // x ∈ exposedNbrs T π v} :=
        { toFun := fun x => ⟨mate T v x.1, hmate_in x⟩
          invFun := fun x => ⟨mate T v x.1, hmate_in x⟩
          left_inv := fun x => Subtype.ext (mate_mate_left T (Finset.mem_filter.1 x.2).2.1)
          right_inv := fun x => Subtype.ext (mate_mate_left T (Finset.mem_filter.1 x.2).2.1) }
      refine ⟨⟨e.symm.trans (inv_I.trans e),
        fun a => by simp [inv_I, mate_mate_left T (Finset.mem_filter.1 (e.symm a).2).2.1],
        fun a => ?_⟩⟩
      have hx := (Finset.mem_filter.1 (e.symm a).2).2
      have hadj : G.Adj (e.symm a).1 (mate T v (e.symm a).1) := mate_adj_right T hx.1
      have hne_ap : a ≠ (e.symm.trans (inv_I.trans e)) a := fun h => by
        have h1 := congrArg (fun z => (e.symm z).1) h
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, inv_I, Equiv.coe_fn_mk] at h1
        exact G.ne_of_adj hadj h1
      simp only [H, Equiv.coe_toEmbedding]
      refine ⟨hne_ap, e.symm a, inv_I (e.symm a), ?_, e.apply_symm_apply a, by simp⟩
      have hmt : mate T (e.symm a).1 (mate T v (e.symm a).1) = v := by
        have hblk := mate_block_eq T hx.1
        obtain ⟨hne1, hne2, _⟩ := mate_spec T hx.1
        exact mate_eq_of_block T hblk (by simp) (by simp) (by simp) hne2.symm (G.ne_of_adj hx.1).symm hne1
      exact ⟨hadj, by change π (mate T (e.symm a).1 (mate T v (e.symm a).1)) ≤ π v; rw [hmt]⟩
    have hbm := log_pm_le_sum_discreteA H hne_pm
    refine hbm.trans (le_of_eq ?_)
    -- Transfer `∑ a : Fin |I_v|, discreteA (H.degree a)` back to `∑ x ∈ exposedNbrs T π v, discreteA ((residualGraph T π v).degree x)`!
    trans (∑ x : {x // x ∈ exposedNbrs T π v}, discreteA ((residualGraph T π v).degree x))
    · refine Fintype.sum_equiv e.symm _ _ fun a => ?_
      congr 1
      convert (show (H.neighborFinset a).card = ((residualGraph T π v).neighborFinset (e.symm a)).card by
        refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
        · intro b hb
          rw [SimpleGraph.mem_neighborFinset] at hb ⊢
          simp only [H, Equiv.coe_toEmbedding] at hb
          obtain ⟨_, x, y, hxy, hx, hy⟩ := hb
          have hx' : x = e.symm a := e.injective (hx.trans (e.apply_symm_apply a).symm)
          have hy' : y = e.symm b := e.injective (hy.trans (e.apply_symm_apply b).symm)
          rwa [← hx', ← hy']
        · intro b₁ _ b₂ _ h; exact e.symm.injective h
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          refine ⟨e y, ?_, e.symm_apply_apply y⟩
          rw [SimpleGraph.mem_neighborFinset]
          simp only [H, Equiv.coe_toEmbedding]
          exact ⟨fun h => (residualGraph T π v).ne_of_adj hy (e.injective (by rw [e.apply_symm_apply, h])),
            e.symm a, y, hy, e.apply_symm_apply a, rfl⟩)
      · convert (SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := a)).symm
      · exact (SimpleGraph.card_neighborFinset_eq_degree (G := residualGraph T π v) (v := e.symm a)).symm
    · rw [← Finset.sum_coe_sort (exposedNbrs T π v)]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [degResidual]
  -- Step 3 & 4: Average `hper_pi` over all `π : Equiv.Perm (Fin n)`!
  -- For EVERY fixed `T : TriangleDecomp G`, prove:
  --   `(1 / n!) * ∑ π, ∑ v, ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)`!
  have hfixed_T : ∀ T : TriangleDecomp G,
      (∑ π : Equiv.Perm (Fin n), ∑ v : Fin n,
        ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x)) / (n.factorial : ℝ) ≤
      ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) := by
    intro T
    let dirEdges : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.Adj p.1 p.2
    have hdir_bound : ∀ v x : Fin n, G.Adj v x →
        (∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm (Fin n) => x ∈ exposedNbrs T π v),
          discreteA (degResidual T π v x)) / (n.factorial : ℝ) ≤
        discreteJ n (codegree G v x) / 2 := by
      intro v x hvx
      set c := codegree G v x
      have hmate_common : mate T v x ∈ Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T hvx, mate_adj_right T hvx⟩
      have hc1 : 1 ≤ c := Finset.card_pos.2 ⟨mate T v x, hmate_common⟩
      -- Case 1: c = 1! Then every neighbor `y` of `x` in `H_v` must be `mate T v x`, so `deg_{H_v}(x) = 1` and `discreteA 1 = 0`!
      rcases eq_or_lt_of_le hc1 with hc_eq1 | hc_ge2
      · have hzero : ∀ π : Equiv.Perm (Fin n), x ∈ exposedNbrs T π v →
            discreteA (degResidual T π v x) = 0 := by
          intro π hπ
          have hdeg1 : degResidual T π v x = 1 := by
            simp only [degResidual, hπ, dite_true, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hsing : (residualGraph T π v).neighborFinset ⟨x, hπ⟩ =
                {⟨mate T v x, by
                  have hx := (Finset.mem_filter.1 hπ).2
                  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T hx.1, hx.2.2, ?_⟩
                  rw [mate_mate_left T hx.1]; exact hx.2.1⟩} := by
              ext ⟨y, hy⟩
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro hadj
                have hy_comm : y ∈ Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w) :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.1, hadj.1⟩
                have hc_le : (Finset.univ.filter fun w => G.Adj v w ∧ G.Adj x w).card ≤ 1 := by
                  change c ≤ 1; omega
                exact Subtype.ext (Finset.card_le_one.1 hc_le y hy_comm (mate T v x) hmate_common)
              · intro hy_eq
                have hy_val : y = mate T v x := congrArg Subtype.val hy_eq
                change G.Adj x y ∧ π (mate T x y) ≤ π v
                rw [hy_val]
                have hmt : mate T x (mate T v x) = v := by
                  have hblk := mate_block_eq T hvx
                  obtain ⟨hne1, hne2, _⟩ := mate_spec T hvx
                  exact mate_eq_of_block T hblk (by simp) (by simp) (by simp) hne2.symm (G.ne_of_adj hvx).symm hne1
                exact ⟨mate_adj_right T hvx, by rw [hmt]⟩
            rw [hsing, Finset.card_singleton]
          rw [hdeg1]; unfold discreteA; simp
        have hsum0 : ∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm (Fin n) => x ∈ exposedNbrs T π v),
            discreteA (degResidual T π v x) = 0 :=
          Finset.sum_eq_zero fun π hπ => hzero π (Finset.mem_filter.1 hπ).2
        rw [hsum0, zero_div]
        have hc1_eq : c ≤ 1 := by omega
        simp [discreteJ, hc1_eq]
      · -- Case 2: c ≥ 2! First note `n ≥ 6` by 9-pair disjointness!
        have hn6 : 6 ≤ n := by
          have hgt1 : 1 < (Finset.univ.filter fun w => G.Adj v w ∧ G.Adj x w).card := hc_ge2
          obtain ⟨y, hy_comm, hy_ne⟩ := Finset.exists_mem_ne hgt1 (mate T v x)
          have hy' := (Finset.mem_filter.1 hy_comm).2
          have hinj6 := six_distinct_of_non_mate T hvx hy'.1 hy'.2 hy_ne
          have := Fintype.card_le_of_injective _ hinj6
          simpa using this
        have hc_not_le1 : ¬ c ≤ 1 := by omega
        have hdiscJ : discreteJ n c / 2 =
            ∑ k ∈ Finset.range n,
              permWeight n k * (2 * piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) / 2 := by
          unfold discreteJ
          simp only [hc_not_le1, ite_false]
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hdiscJ]
        -- Partition `{π | x ∈ exposedNbrs T π v}` by `k = (π v).1 ∈ Finset.range n`!
        let Sk : ℕ → Finset (Equiv.Perm (Fin n)) := fun k =>
          Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (π v).1 = k ∧ π x < π v ∧ π (mate T v x) < π v
        have hpart : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => x ∈ exposedNbrs T π v) =
            (Finset.range n).biUnion Sk := by
          ext π
          simp only [Sk, exposedNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨(π v).1, (π v).2, rfl, h1, h2⟩
          · rintro ⟨k, _, hk, h1, h2⟩; exact ⟨hvx, h1, h2⟩
        have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) Sk := by
          intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.2 fun π h1 h2 =>
            hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
        rw [hpart, Finset.sum_biUnion hdisj, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← div_eq_mul_inv]
        have hkn : k < n := Finset.mem_range.1 hk
        let kf : Fin n := ⟨k, hkn⟩
        -- Exact cardinality of `Sk k`: `k * (k - 1) * (n - 3)!`!
        have hSk_card : (Sk k).card = k.descFactorial 2 * (n - 3).factorial := by
          let u2 : Fin 2 ↪ Fin n :=
            ⟨![x, mate T v x], fun i j h => by
              fin_cases i <;> fin_cases j <;> simp_all [(mate_spec T hvx).2.1.symm]⟩
          have hu2 : ∀ i : Fin 2, u2 i ≠ v := fun i => by
            fin_cases i
            · exact (G.ne_of_adj hvx).symm
            · exact (mate_spec T hvx).1
          have hSk_eq : Sk k = Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              π v = kf ∧ ∀ i : Fin 2, π (u2 i) < kf := by
            ext π
            simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, kf]
            constructor
            · rintro ⟨hk1, h1, h2⟩
              have hvk : π v = ⟨k, hkn⟩ := Fin.ext hk1
              refine ⟨hvk, fun i => ?_⟩
              fin_cases i
              · change π x < ⟨k, hkn⟩; rwa [← hvk]
              · change π (mate T v x) < ⟨k, hkn⟩; rwa [← hvk]
            · rintro ⟨hvk, hall⟩
              refine ⟨congrArg Fin.val hvk, ?_, ?_⟩
              · have h0 := hall 0; change π x < ⟨k, hkn⟩ at h0; rwa [hvk]
              · have h1 := hall 1; change π (mate T v x) < ⟨k, hkn⟩ at h1; rwa [hvk]
          rw [hSk_eq, card_perm_fix_lt v u2 hu2 kf]
          rfl
        -- If `k < 2`, `Sk k = ∅`, and RHS is 0!
        rcases lt_or_ge k 2 with hk2 | hk2
        · have hk01 : k = 0 ∨ k = 1 := by omega
          have hcard0 : (Sk k).card = 0 := by
            rw [hSk_card]; rcases hk01 with rfl | rfl <;> simp [Nat.descFactorial]
          have hemp : Sk k = ∅ := Finset.card_eq_zero.1 hcard0
          rw [hemp, Finset.sum_empty, zero_div]
          have hw0 : permWeight n k = 0 := by
            unfold permWeight; rcases hk01 with rfl | rfl <;> simp
          rw [hw0, zero_mul, zero_div]
        · -- `k ≥ 2`: `Sk k` is nonempty! Apply `discreteA_jensen` over `π ∈ Sk k`!
          have hSk_pos : 0 < (Sk k).card := by
            rw [hSk_card]
            have h1 : 0 < k.descFactorial 2 := by
              rw [Nat.descFactorial_succ, Nat.descFactorial_one]; exact Nat.mul_pos (by omega) (by omega)
            exact Nat.mul_pos h1 (Nat.factorial_pos _)
          have hSk_pos_r : (0 : ℝ) < ((Sk k).card : ℝ) := by exact_mod_cast hSk_pos
          -- Exact ratio `(Sk k).card / n! = permWeight n k`!
          have hratio : ((Sk k).card : ℝ) / (n.factorial : ℝ) = permWeight n k := by
            rw [hSk_card, Nat.descFactorial_succ, Nat.descFactorial_one]
            unfold permWeight
            have hfac_n : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
              have h1 := Nat.mul_factorial_pred (by omega : n ≠ 0)
              have h2 := Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
              have h3 := Nat.mul_factorial_pred (by omega : n - 2 ≠ 0)
              have e1 : n - 1 - 1 = n - 2 := by omega
              have e2 : n - 2 - 1 = n - 3 := by omega
              rw [e1] at h2; rw [e2] at h3
              calc n.factorial = n * (n - 1).factorial := h1.symm
                _ = n * ((n - 1) * (n - 2).factorial) := by rw [h2]
                _ = n * ((n - 1) * ((n - 2) * (n - 3).factorial)) := by rw [h3]
                _ = n * (n - 1) * (n - 2) * (n - 3).factorial := by ring
            rw [hfac_n]
            push_cast
            have hne_f : ((n - 3).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
            field_simp
          -- Compute the exact sum of degrees `∑ π ∈ Sk k, deg_{H_v}(x)`!
          let degAt : Equiv.Perm (Fin n) → ℕ := fun π =>
            if hπ : x ∈ exposedNbrs T π v then (residualGraph T π v).degree ⟨x, hπ⟩ else 1
          have hdeg_ge1 : ∀ π ∈ Sk k, 1 ≤ degAt π := by
            intro π hπ
            have hx_in : x ∈ exposedNbrs T π v := by
              have h := (Finset.mem_filter.1 hπ).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvx, h.2.1, h.2.2⟩
            dsimp only [degAt]; simp only [hx_in, dite_true, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_pos.2 ⟨⟨mate T v x, ?_⟩, ?_⟩
            · have hx := (Finset.mem_filter.1 hx_in).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T hx.1, hx.2.2, ?_⟩
              rw [mate_mate_left T hx.1]; exact hx.2.1
            · rw [SimpleGraph.mem_neighborFinset]
              have hmt : mate T x (mate T v x) = v := by
                have hblk := mate_block_eq T hvx
                obtain ⟨hne1, hne2, _⟩ := mate_spec T hvx
                exact mate_eq_of_block T hblk (by simp) (by simp) (by simp) hne2.symm (G.ne_of_adj hvx).symm hne1
              exact ⟨mate_adj_right T hvx, by rw [hmt]⟩
          have hdeg_sum : (∑ π ∈ Sk k, (degAt π : ℝ)) =
              ((Sk k).card : ℝ) * (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) := by
            -- For each `π ∈ Sk k`, `degAt π = 1 + |{y ∈ common \ {mate T v x} | π y < k ∧ π (mate T v y) < k ∧ π (mate T x y) < k}|`!
            let rest : Finset (Fin n) := (Finset.univ.filter fun w => G.Adj v w ∧ G.Adj x w).erase (mate T v x)
            have hrest_card : rest.card = c - 1 := by
              dsimp only [rest]; rw [Finset.card_erase_of_mem hmate_common]; rfl
            have hdeg_eq : ∀ π ∈ Sk k,
                degAt π = 1 + (rest.filter fun y =>
                  π y < kf ∧ π (mate T v y) < kf ∧ π (mate T x y) < kf).card := by
              intro π hπ
              have hπ' := (Finset.mem_filter.1 hπ).2
              have hvk : π v = kf := Fin.ext hπ'.1
              have hx_in : x ∈ exposedNbrs T π v :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hvx, hπ'.2.1, hπ'.2.2⟩
              dsimp only [degAt]; simp only [hx_in, dite_true, ← SimpleGraph.card_neighborFinset_eq_degree]
              -- Biject `neighborFinset ⟨x, hx_in⟩` with `insert (mate T v x) (rest.filter ...)`!
              have hbij : ((residualGraph T π v).neighborFinset ⟨x, hx_in⟩).card =
                  (insert (mate T v x) (rest.filter fun y =>
                    π y < kf ∧ π (mate T v y) < kf ∧ π (mate T x y) < kf)).card := by
                refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
                · intro ⟨y, hy⟩ hmem
                  rw [SimpleGraph.mem_neighborFinset] at hmem
                  by_cases hym : y = mate T v x
                  · change y ∈ insert (mate T v x) _
                    rw [hym]; exact Finset.mem_insert_self _ _
                  · apply Finset.mem_insert_of_mem
                    have hy' := (Finset.mem_filter.1 hy).2
                    refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hym,
                      Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'.1, hmem.1⟩⟩,
                      hvk ▸ hy'.2.1, hvk ▸ hy'.2.2, ?_⟩
                    have hne_v : mate T x y ≠ v := fun h => by
                      have h6 := six_distinct_of_non_mate T hvx hy'.1 hmem.1 hym
                      exact absurd (h6 (show (![v, x, mate T v x, y, mate T v y, mate T x y] 0) =
                        (![v, x, mate T v x, y, mate T v y, mate T x y] 5) from h.symm)) (by decide)
                    exact lt_of_le_of_ne (hvk ▸ hmem.2) (by rw [← hvk]; exact π.injective.ne hne_v)
                · intro a _ b _ h; exact Subtype.ext h
                · intro y hy
                  rcases Finset.mem_insert.1 hy with rfl | hy'
                  · refine ⟨⟨mate T v x, ?_⟩, ?_, rfl⟩
                    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mate_adj_left T hvx, hπ'.2.2, ?_⟩
                      rw [mate_mate_left T hvx]; exact hπ'.2.1
                    · rw [SimpleGraph.mem_neighborFinset]
                      have hmt : mate T x (mate T v x) = v := by
                        have hblk := mate_block_eq T hvx
                        obtain ⟨hne1, hne2, _⟩ := mate_spec T hvx
                        exact mate_eq_of_block T hblk (by simp) (by simp) (by simp) hne2.symm (G.ne_of_adj hvx).symm hne1
                      exact ⟨mate_adj_right T hvx, by rw [hmt]⟩
                  · rw [Finset.mem_filter] at hy'
                    have hy_comm := (Finset.mem_filter.1 (Finset.mem_erase.1 hy'.1).2).2
                    refine ⟨⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_comm.1,
                      hvk.symm ▸ hy'.2.1, hvk.symm ▸ hy'.2.2.1⟩⟩, ?_, rfl⟩
                    rw [SimpleGraph.mem_neighborFinset]
                    exact ⟨hy_comm.2, (hvk.symm ▸ hy'.2.2.2).le⟩
              rw [hbij, Finset.card_insert_of_notMem (by simp [rest]), add_comm]
            -- Sum over `π ∈ Sk k` and swap sum with `y ∈ rest`!
            have hsum_nat : ∑ π ∈ Sk k, degAt π =
                (Sk k).card + ∑ y ∈ rest, (Sk k |>.filter fun π =>
                  π y < kf ∧ π (mate T v y) < kf ∧ π (mate T x y) < kf).card := by
              rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
            -- For each `y ∈ rest`, apply `card_perm_fix_lt` with `r = 5` using `six_distinct_of_non_mate`!
            have hper_y : ∀ y ∈ rest,
                ((Sk k).filter fun π => π y < kf ∧ π (mate T v y) < kf ∧ π (mate T x y) < kf).card =
                k.descFactorial 5 * (n - 6).factorial := by
              intro y hy
              have hy_ne : y ≠ mate T v x := (Finset.mem_erase.1 hy).1
              have hy_comm := (Finset.mem_filter.1 (Finset.mem_erase.1 hy).2).2
              have hinj6 := six_distinct_of_non_mate T hvx hy_comm.1 hy_comm.2 hy_ne
              let u5 : Fin 5 ↪ Fin n :=
                ⟨fun i => ![v, x, mate T v x, y, mate T v y, mate T x y] i.succ,
                  fun i j h => Fin.succ_injective _ (hinj6 h)⟩
              have hu5 : ∀ i : Fin 5, u5 i ≠ v := fun i h =>
                absurd (hinj6 (h : ![v, x, mate T v x, y, mate T v y, mate T x y] i.succ =
                  ![v, x, mate T v x, y, mate T v y, mate T x y] 0)) (Fin.succ_ne_zero i)
              have hfilt_eq : (Sk k).filter (fun π => π y < kf ∧ π (mate T v y) < kf ∧ π (mate T x y) < kf) =
                  Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = kf ∧ ∀ i : Fin 5, π (u5 i) < kf := by
                ext π
                simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, kf]
                constructor
                · rintro ⟨⟨hk1, h1, h2⟩, h3, h4, h5⟩
                  have hvk : π v = ⟨k, hkn⟩ := Fin.ext hk1
                  refine ⟨hvk, fun i => ?_⟩
                  fin_cases i
                  · change π x < ⟨k, hkn⟩; rwa [← hvk]
                  · change π (mate T v x) < ⟨k, hkn⟩; rwa [← hvk]
                  · change π y < ⟨k, hkn⟩; exact h3
                  · change π (mate T v y) < ⟨k, hkn⟩; exact h4
                  · change π (mate T x y) < ⟨k, hkn⟩; exact h5
                · rintro ⟨hvk, hall⟩
                  refine ⟨⟨congrArg Fin.val hvk, ?_, ?_⟩, ?_, ?_, ?_⟩
                  · have h0 := hall 0; change π x < ⟨k, hkn⟩ at h0; rwa [hvk]
                  · have h1 := hall 1; change π (mate T v x) < ⟨k, hkn⟩ at h1; rwa [hvk]
                  · exact hall 2
                  · exact hall 3
                  · exact hall 4
              rw [hfilt_eq, card_perm_fix_lt v u5 hu5 kf]
              rfl
            rw [← Nat.cast_sum, hsum_nat, Finset.sum_congr rfl hper_y, Finset.sum_const, smul_eq_mul,
              hrest_card]
            push_cast
            -- Check `(k.descFactorial 5 * (n - 6)!) = (Sk k).card * permProb3 n k`!
            have hterm_eq : ((k.descFactorial 5 : ℕ) : ℝ) * ((n - 6).factorial : ℝ) =
                ((Sk k).card : ℝ) * permProb3 n k := by
              rw [hSk_card]
              unfold permProb3
              have hfac3 : (n - 3).factorial = (n - 3) * (n - 4) * (n - 5) * (n - 6).factorial := by
                have a1 := Nat.mul_factorial_pred (by omega : n - 3 ≠ 0)
                have a2 := Nat.mul_factorial_pred (by omega : n - 4 ≠ 0)
                have a3 := Nat.mul_factorial_pred (by omega : n - 5 ≠ 0)
                have e1 : n - 3 - 1 = n - 4 := by omega
                have e2 : n - 4 - 1 = n - 5 := by omega
                have e3 : n - 5 - 1 = n - 6 := by omega
                rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
                calc (n - 3).factorial = (n - 3) * (n - 4).factorial := a1.symm
                  _ = (n - 3) * ((n - 4) * (n - 5).factorial) := by rw [a2]
                  _ = (n - 3) * ((n - 4) * ((n - 5) * (n - 6).factorial)) := by rw [a3]
                  _ = (n - 3) * (n - 4) * (n - 5) * (n - 6).factorial := by ring
              have hdesc5 : k.descFactorial 5 = k.descFactorial 2 * ((k - 2) * (k - 3) * (k - 4)) := by
                simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
                ring
              rw [hdesc5, hfac3]
              push_cast
              have hn3 : ((n - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 3 ≠ 0)
              have hn4 : ((n - 4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 4 ≠ 0)
              have hn5 : ((n - 5 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 5 ≠ 0)
              field_simp
            rw [hterm_eq]; ring
          -- Apply `discreteA_jensen` on `Sk k` with constant weights `1`!
          have hjensen := discreteA_jensen (Sk k) (fun _ => (1 : ℝ)) degAt
            (fun _ _ => zero_le_one) (by simp [hSk_pos_r]) hdeg_ge1
          simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hjensen
          rw [hdeg_sum, mul_div_cancel_left₀ _ hSk_pos_r.ne'] at hjensen
          have hsum_eq : ∑ π ∈ Sk k, discreteA (degResidual T π v x) =
              ∑ π ∈ Sk k, discreteA (degAt π) := by
            refine Finset.sum_congr rfl fun π hπ => ?_
            have hx_in : x ∈ exposedNbrs T π v := by
              have h := (Finset.mem_filter.1 hπ).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvx, h.2.1, h.2.2⟩
            simp [degResidual, degAt, hx_in]
          rw [hsum_eq]
          have hmul := (div_le_iff₀ hSk_pos_r).1 hjensen
          calc (∑ π ∈ Sk k, discreteA (degAt π)) / (n.factorial : ℝ)
              ≤ (piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) * ((Sk k).card : ℝ)) / (n.factorial : ℝ) :=
                div_le_div_of_nonneg_right hmul hfact_pos.le
            _ = (((Sk k).card : ℝ) / (n.factorial : ℝ)) * piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k) := by ring
            _ = permWeight n k * (2 * piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k)) / 2 := by
                rw [hratio]; ring
    -- Sum `hdir_bound` over all directed edges `(v, x)` of `G` and note each undirected edge appears TWICE!
    have hsum_dir :
        (∑ π : Equiv.Perm (Fin n), ∑ v : Fin n,
          ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x)) / (n.factorial : ℝ) ≤
        ∑ p ∈ dirEdges, discreteJ n (codegree G p.1 p.2) / 2 := by
      have hLHS :
          ∑ π : Equiv.Perm (Fin n), ∑ v : Fin n,
            ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x) =
          ∑ p ∈ dirEdges, ∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm (Fin n) => p.2 ∈ exposedNbrs T π p.1),
            discreteA (degResidual T π p.1 p.2) := by
        have h1 : ∀ π : Equiv.Perm (Fin n),
            ∑ v : Fin n, ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x) =
            ∑ p ∈ dirEdges, if p.2 ∈ exposedNbrs T π p.1 then discreteA (degResidual T π p.1 p.2) else 0 := by
          intro π
          dsimp only [dirEdges]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [show exposedNbrs T π v = Finset.univ.filter (fun x => x ∈ exposedNbrs T π v) by simp,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ exposedNbrs T π v
          · have hadj : G.Adj v x := (Finset.mem_filter.1 hx).2.1
            simp [hx, hadj]
          · simp [hx]
        rw [Finset.sum_congr rfl fun π _ => h1 π, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_filter]
      rw [hLHS, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← div_eq_mul_inv]
      exact hdir_bound p.1 p.2 (Finset.mem_filter.1 hp).2
    refine hsum_dir.trans (le_of_eq ?_)
    -- Show `∑ p ∈ dirEdges, discreteJ n (codegree G p.1 p.2) / 2 = ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)`!
    have hdouble :
        ∑ p ∈ dirEdges, discreteJ n (codegree G p.1 p.2) / 2 =
        ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) := by
      have hmaps : ∀ p ∈ dirEdges, s(p.1, p.2) ∈ G.edgeFinset := fun p hp =>
        SimpleGraph.mem_edgeFinset.2 (Finset.mem_filter.1 hp).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have hne : u ≠ v := G.ne_of_adj huv
      have hfib : dirEdges.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair (fun h => hne (congrArg Prod.fst h))]
      have hsymm : codegree G v u = codegree G u v := by
        unfold codegree; congr 1; ext w; simp [and_comm]
      have hedge : edgeCodegree G s(u, v) = codegree G u v := by
        unfold edgeCodegree codegree; congr 1; ext w; simp [Sym2.mem_iff]
      rw [hsymm, hedge]
      ring
    exact hdouble
  -- Combine `hper_pi` averaged over `π : Equiv.Perm (Fin n)` with `hfixed_T`!
  have hsum_pi : (n.factorial : ℝ) * Real.log (tdCount G : ℝ) ≤
      (∑ π : Equiv.Perm (Fin n), ∑ T : TriangleDecomp G, ∑ v : Fin n,
        ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x)) / (tdCount G : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    calc (n.factorial : ℝ) * Real.log (tdCount G : ℝ)
        = ∑ _π : Equiv.Perm (Fin n), Real.log (tdCount G : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun π _ => by rw [← div_eq_mul_inv]; exact hper_pi π
  rw [le_div_iff₀ htd_pos, Finset.sum_comm] at hsum_pi
  have hsum_T :
      ∑ T : TriangleDecomp G, ∑ π : Equiv.Perm (Fin n), ∑ v : Fin n,
        ∑ x ∈ exposedNbrs T π v, discreteA (degResidual T π v x) ≤
      (tdCount G : ℝ) * ((n.factorial : ℝ) * ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)) := by
    calc _ ≤ ∑ _T : TriangleDecomp G,
            ((n.factorial : ℝ) * ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)) :=
          Finset.sum_le_sum fun T _ => by
            have := (div_le_iff₀ hfact_pos).1 (hfixed_T T); linarith
      _ = (tdCount G : ℝ) * ((n.factorial : ℝ) * ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hmul_pos : (0 : ℝ) < (n.factorial : ℝ) * (tdCount G : ℝ) := mul_pos hfact_pos htd_pos
  nlinarith

end StsSubsystems.UniversalEntropy

end
