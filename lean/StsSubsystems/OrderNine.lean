module

public import StsSubsystems.GreedyExtract

/-!
# Exact count `stsCount 9 = 840` (uniqueness of the affine plane `AG(2, 3)`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves `stsCount 9 = 840` unconditionally with zero `native_decide` by showing that every
`SteinerTripleSystem 9` is isomorphic to the affine plane `AG(2, 3)` with exactly
`9 * 8 * 6 = 432` isomorphisms (one per non-collinear affine frame `(a, b, c)`), whence
`stsCount 9 * 432 = 9! = 362880` and `stsCount 9 = 840`.
-/

@[expose] public section

namespace StsSubsystems.OrderNine

open Finset PalomarStsSubsystems StsSubsystems.GreedyExtract
open scoped Classical

/-- The 12 lines of the affine plane `AG(2, 3)` on `Fin 9`. -/
def affinePlane : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {3, 4, 5}, {6, 7, 8},
   {0, 3, 6}, {1, 4, 7}, {2, 5, 8},
   {0, 4, 8}, {1, 5, 6}, {2, 3, 7},
   {0, 5, 7}, {1, 3, 8}, {2, 4, 6}}

lemma affinePlane_isSTS : IsSTS affinePlane := by
  refine ⟨by decide +kernel, ?_⟩
  have h1 : ∀ u v : Fin 9, u ≠ v → ∃ b ∈ affinePlane, u ∈ b ∧ v ∈ b := by decide +kernel
  have h2 : ∀ b₁ ∈ affinePlane, ∀ b₂ ∈ affinePlane, ∀ u v : Fin 9,
      u ≠ v → u ∈ b₁ → v ∈ b₁ → u ∈ b₂ → v ∈ b₂ → b₁ = b₂ := by decide +kernel
  intro u v huv
  obtain ⟨b, hb, hu, hv⟩ := h1 u v huv
  exact ⟨b, ⟨hb, hu, hv⟩, fun b' ⟨hb', hu', hv'⟩ => h2 b' hb' b hb u v huv hu' hv' hu hv⟩

/-- Relabelling a system of blocks on `Fin 9` by a permutation `σ : Equiv.Perm (Fin 9)`. -/
def relabel9 (σ : Equiv.Perm (Fin 9)) (B : Finset (Finset (Fin 9))) : Finset (Finset (Fin 9)) :=
  B.image (fun b => b.image σ)

lemma relabel9_isSTS (σ : Equiv.Perm (Fin 9)) {B : Finset (Finset (Fin 9))} (hB : IsSTS B) :
    IsSTS (relabel9 σ B) := by
  refine ⟨fun b hb => ?_, fun u v huv => ?_⟩
  · rcases Finset.mem_image.1 hb with ⟨b₀, hb₀, rfl⟩
    rw [Finset.card_image_of_injective _ σ.injective, hB.1 b₀ hb₀]
  · obtain ⟨b₀, ⟨hb₀, hu₀, hv₀⟩, huniq⟩ := hB.2 (σ.symm u) (σ.symm v) (σ.symm.injective.ne huv)
    refine ⟨b₀.image σ, ⟨Finset.mem_image_of_mem _ hb₀,
      Finset.mem_image.2 ⟨σ.symm u, hu₀, σ.apply_symm_apply u⟩,
      Finset.mem_image.2 ⟨σ.symm v, hv₀, σ.apply_symm_apply v⟩⟩, ?_⟩
    rintro b ⟨hb, hu, hv⟩
    rcases Finset.mem_image.1 hb with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.1 hu with ⟨x, hx, hxu⟩
    rcases Finset.mem_image.1 hv with ⟨y, hy, hyv⟩
    have hx' : x = σ.symm u := by rw [← hxu, σ.symm_apply_apply]
    have hy' : y = σ.symm v := by rw [← hyv, σ.symm_apply_apply]
    subst hx'; subst hy'
    rw [huniq b₁ ⟨hb₁, hx, hy⟩]

/-- Helper: in any `STS(9)`, if a vertex `v` lies in three known blocks `{v, a₁, b₁}`, `{v, a₂, b₂}`,
`{v, a₃, b₃}` whose 7 points `{v, a₁, b₁, a₂, b₂, a₃, b₃}` are pairwise distinct, and `x, y` are the
remaining two points of `Fin 9`, then `squagMul S v x = y`. -/
lemma fourth_block_at {S : SteinerTripleSystem 9} {v a₁ b₁ a₂ b₂ a₃ b₃ x y : Fin 9}
    (h1 : squagMul S v a₁ = b₁) (h2 : squagMul S v a₂ = b₂) (h3 : squagMul S v a₃ = b₃)
    (hvx : v ≠ x)
    (hx1 : x ≠ a₁) (hx2 : x ≠ b₁) (hx3 : x ≠ a₂) (hx4 : x ≠ b₂) (hx5 : x ≠ a₃) (hx6 : x ≠ b₃)
    (hcover : squagMul S v x ∈ ({v, a₁, b₁, a₂, b₂, a₃, b₃, x, y} : Finset (Fin 9))) :
    squagMul S v x = y := by
  set w := squagMul S v x
  have hne_v : w ≠ v := (squagMul_mem_block S hvx).1
  have hne_x : w ≠ x := (squagMul_mem_block S hvx).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcover
  rcases hcover with hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact absurd hw hne_v
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, h1] at this; exact absurd this hx2
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, ← h1, squagMul_mul_left] at this; exact absurd this hx1
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, h2] at this; exact absurd this hx4
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, ← h2, squagMul_mul_left] at this; exact absurd this hx3
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, h3] at this; exact absurd this hx6
  · have := congrArg (squagMul S v) hw
    rw [squagMul_mul_left, ← h3, squagMul_mul_left] at this; exact absurd this hx5
  · exact absurd hw hne_x
  · exact hw

set_option maxHeartbeats 800000 in
/-- Every `STS(9)` has `|Iso S| = 432` permutations mapping `affinePlane` to `S.1`. -/
lemma card_iso_nine (S : SteinerTripleSystem 9) :
    Fintype.card {σ : Equiv.Perm (Fin 9) // relabel9 σ affinePlane = S.1} = 432 := by
  let Frame := Σ a : Fin 9, Σ b : {b : Fin 9 // b ≠ a},
    {c : Fin 9 // c ≠ a ∧ c ≠ b.1 ∧ c ≠ squagMul S a b.1}
  have hFrame_card : Fintype.card Frame = 432 := by
    have hc : ∀ (a : Fin 9) (b : {b : Fin 9 // b ≠ a}),
        Fintype.card {c : Fin 9 // c ≠ a ∧ c ≠ b.1 ∧ c ≠ squagMul S a b.1} = 6 := by
      intro a b
      have hne1 : squagMul S a b.1 ≠ a := (squagMul_mem_block S b.2.symm).1
      have hne2 : squagMul S a b.1 ≠ b.1 := (squagMul_mem_block S b.2.symm).2.1
      have h3 : ({a, b.1, squagMul S a b.1} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [b.2.symm, hne1.symm]),
          Finset.card_insert_of_notMem (by simp [hne2.symm]), Finset.card_singleton]
      have hset : (Finset.univ.filter fun c : Fin 9 => c ≠ a ∧ c ≠ b.1 ∧ c ≠ squagMul S a b.1) =
          ({a, b.1, squagMul S a b.1} : Finset (Fin 9))ᶜ := by
        ext c; simp
      rw [Fintype.card_subtype, hset, Finset.card_compl, Fintype.card_fin, h3]
    have hb : ∀ a : Fin 9, Fintype.card {b : Fin 9 // b ≠ a} = 8 := fun a => by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp only [Frame, Fintype.card_sigma, hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, hb,
      Fintype.card_fin]
  -- Helper: given an isomorphism `σ`, `σ` is a quasigroup homomorphism from `affinePlane` to `S`.
  have hmem_of_iso : ∀ (σ : Equiv.Perm (Fin 9)), relabel9 σ affinePlane = S.1 →
      ∀ (i j k : Fin 9), ({i, j, k} : Finset (Fin 9)) ∈ affinePlane →
        i ≠ j → i ≠ k → j ≠ k → squagMul S (σ i) (σ j) = σ k := by
    intro σ hσ i j k hmem hij hik hjk
    have hb : ({σ i, σ j, σ k} : Finset (Fin 9)) ∈ S.1 := by
      rw [← hσ]
      exact Finset.mem_image.2 ⟨{i, j, k}, hmem, by simp⟩
    exact squagMul_eq_of_block S hb (by simp) (by simp) (by simp)
      (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)
  -- Map `Iso S → Frame` by sending `σ ↦ (σ 0, σ 1, σ 3)`.
  let toFrame : {σ : Equiv.Perm (Fin 9) // relabel9 σ affinePlane = S.1} → Frame :=
    fun ⟨σ, hσ⟩ =>
      ⟨σ 0, ⟨σ 1, σ.injective.ne (by decide)⟩,
        ⟨σ 3, σ.injective.ne (by decide), σ.injective.ne (by decide), by
          rw [hmem_of_iso σ hσ 0 1 2 (by decide) (by decide) (by decide) (by decide)]
          exact σ.injective.ne (by decide)⟩⟩
  -- Injectivity of `toFrame`: `(σ 0, σ 1, σ 3)` uniquely determines all 9 values of `σ`!
  have hinj : Function.Injective toFrame := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
    have h0 : σ 0 = τ 0 := congrArg (fun p => p.1) h
    have h1 : σ 1 = τ 1 := congrArg (fun p => p.2.1.1) h
    have h3 : σ 3 = τ 3 := congrArg (fun p => p.2.2.1) h
    have h2 : σ 2 = τ 2 := by
      rw [← hmem_of_iso σ hσ 0 1 2 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 0 1 2 (by decide) (by decide) (by decide) (by decide), h0, h1]
    have h6 : σ 6 = τ 6 := by
      rw [← hmem_of_iso σ hσ 0 3 6 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 0 3 6 (by decide) (by decide) (by decide) (by decide), h0, h3]
    have h8 : σ 8 = τ 8 := by
      rw [← hmem_of_iso σ hσ 1 3 8 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 1 3 8 (by decide) (by decide) (by decide) (by decide), h1, h3]
    have h4 : σ 4 = τ 4 := by
      rw [← hmem_of_iso σ hσ 0 8 4 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 0 8 4 (by decide) (by decide) (by decide) (by decide), h0, h8]
    have h7 : σ 7 = τ 7 := by
      rw [← hmem_of_iso σ hσ 1 4 7 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 1 4 7 (by decide) (by decide) (by decide) (by decide), h1, h4]
    have h5 : σ 5 = τ 5 := by
      rw [← hmem_of_iso σ hσ 3 4 5 (by decide) (by decide) (by decide) (by decide),
        ← hmem_of_iso τ hτ 3 4 5 (by decide) (by decide) (by decide) (by decide), h3, h4]
    apply Subtype.ext; apply Equiv.ext; intro x
    fin_cases x <;> assumption
  -- Surjectivity of `toFrame`: construct `σ` explicitly from any affine frame `(a, b, c)`!
  have hsurj : Function.Surjective toFrame := by
    rintro ⟨a, ⟨b, hba⟩, ⟨c, hca, hcb, hcab⟩⟩
    have hab : a ≠ b := hba.symm
    set p2 := squagMul S a b
    set p6 := squagMul S a c
    set p8 := squagMul S b c
    set p4 := squagMul S a p8
    set p7 := squagMul S b p4
    set p5 := squagMul S c p4
    have hab_eq : squagMul S a b = p2 := rfl
    have hac_eq : squagMul S a c = p6 := rfl
    have hbc_eq : squagMul S b c = p8 := rfl
    have hap8_eq : squagMul S a p8 = p4 := rfl
    have hbp4_eq : squagMul S b p4 = p7 := rfl
    have hcp4_eq : squagMul S c p4 = p5 := rfl
    have hba_eq : squagMul S b a = p2 := by rw [squagMul_comm]
    have hca_eq : squagMul S c a = p6 := by rw [squagMul_comm]
    have hcb_eq : squagMul S c b = p8 := by rw [squagMul_comm]
    have hp4a_eq : squagMul S p4 a = p8 := by rw [squagMul_comm, squagMul_mul_left]
    have hp4b_eq : squagMul S p4 b = p7 := by rw [squagMul_comm]
    have hp4c_eq : squagMul S p4 c = p5 := by rw [squagMul_comm]
    have hp2a_eq : squagMul S p2 a = b := by rw [squagMul_comm, squagMul_mul_left]
    have hp6a_eq : squagMul S p6 a = c := by rw [squagMul_comm, squagMul_mul_left]
    -- Helper: cancellation `squagMul S u x = squagMul S u y → x = y`
    have hcancel_l : ∀ u x y, squagMul S u x = squagMul S u y → x = y := fun u x y h => by
      have := congrArg (squagMul S u) h; simpa [squagMul_mul_left] using this
    have hcancel_r : ∀ u x y, squagMul S x u = squagMul S y u → x = y := fun u x y h => by
      have := congrArg (fun z => squagMul S z u) h; simpa [squagMul_mul_right] using this
    -- Prove the first 7 points `a, b, p2, c, p6, p8, p4` are pairwise distinct:
    have hp2_a : p2 ≠ a := (squagMul_mem_block S hab).1
    have hp2_b : p2 ≠ b := (squagMul_mem_block S hab).2.1
    have hp6_a : p6 ≠ a := (squagMul_mem_block S hca.symm).1
    have hp6_c : p6 ≠ c := (squagMul_mem_block S hca.symm).2.1
    have hp6_b : p6 ≠ b := fun h => hcab (by
      have := congrArg (squagMul S a) h; rw [squagMul_mul_left] at this; exact this)
    have hp6_p2 : p6 ≠ p2 := fun h => hcb (hcancel_l a c b h)
    have hp8_b : p8 ≠ b := (squagMul_mem_block S hcb.symm).1
    have hp8_c : p8 ≠ c := (squagMul_mem_block S hcb.symm).2.1
    have hp8_a : p8 ≠ a := fun h => hcab (by
      have := congrArg (squagMul S b) h; rw [squagMul_mul_left, squagMul_comm] at this; exact this)
    have hp8_p2 : p8 ≠ p2 := fun h => hca (by
      have h' : squagMul S b c = squagMul S b a := by
        calc squagMul S b c = p8 := rfl
          _ = p2 := h
          _ = squagMul S a b := rfl
          _ = squagMul S b a := squagMul_comm S a b
      exact hcancel_l b c a h')
    have hp8_p6 : p8 ≠ p6 := fun h => hab (hcancel_r c a b h.symm)
    have hp4_a : p4 ≠ a := (squagMul_mem_block S hp8_a.symm).1
    have hp4_p8 : p4 ≠ p8 := (squagMul_mem_block S hp8_a.symm).2.1
    have hp4_b : p4 ≠ b := fun h => hp8_p2 (by
      have := congrArg (squagMul S a) h; rw [squagMul_mul_left] at this; exact this)
    have hp4_p2 : p4 ≠ p2 := fun h => hp8_b (hcancel_l a p8 b h)
    have hp4_c : p4 ≠ c := fun h => hp8_p6 (by
      have := congrArg (squagMul S a) h; rw [squagMul_mul_left] at this; exact this)
    have hp4_p6 : p4 ≠ p6 := fun h => hp8_c (hcancel_l a p8 c h)
    -- Prove `p7 = squagMul S b p4` is distinct from all 7 points `a, b, p2, c, p6, p8, p4`!
    have hp7_b : p7 ≠ b := (squagMul_mem_block S hp4_b.symm).1
    have hp7_p4 : p7 ≠ p4 := (squagMul_mem_block S hp4_b.symm).2.1
    have hp7_a : p7 ≠ a := fun h => hp4_p2 (by
      have := congrArg (squagMul S b) h; rw [squagMul_mul_left, squagMul_comm] at this; exact this)
    have hp7_p2 : p7 ≠ p2 := fun h => hp4_a (by
      have h' : squagMul S b p4 = squagMul S b a := by
        calc squagMul S b p4 = p7 := rfl
          _ = p2 := h
          _ = squagMul S a b := rfl
          _ = squagMul S b a := squagMul_comm S a b
      exact hcancel_l b p4 a h')
    have hp7_c : p7 ≠ c := fun h => hp4_p8 (by
      have := congrArg (squagMul S b) h; rw [squagMul_mul_left] at this; exact this)
    have hp7_p8 : p7 ≠ p8 := fun h => hp4_c (hcancel_l b p4 c h)
    have hp7_p6 : p7 ≠ p6 := by
      intro h76
      let g7 : Fin 7 → Fin 9 := ![a, b, p2, c, p6, p8, p4]
      have hg7_inj : Function.Injective g7 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g7] at hij ⊢ <;>
          first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
      let S7 : Finset (Fin 9) := Finset.univ.image g7
      have hS7_card : S7.card = 7 := by
        dsimp only [S7]; rw [Finset.card_image_of_injective _ hg7_inj, Finset.card_univ, Fintype.card_fin]
      have hcomp_card : (S7ᶜ : Finset (Fin 9)).card = 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hS7_card]
      obtain ⟨x, y, _hxy, hcomp_eq⟩ := Finset.card_eq_two.1 hcomp_card
      have hx_not : ∀ i : Fin 7, x ≠ g7 i := fun i hi =>
        Finset.mem_compl.1 (hcomp_eq ▸ Finset.mem_insert_self x {y}) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩)
      have hcov : ∀ z : Fin 9, z ∈ ({a, b, p2, c, p6, p8, p4, x, y} : Finset (Fin 9)) := by
        intro z
        by_cases hz : z ∈ S7
        · rcases Finset.mem_image.1 hz with ⟨i, _, rfl⟩
          fin_cases i <;> simp [g7]
        · have hz' : z ∈ ({x, y} : Finset (Fin 9)) := hcomp_eq ▸ Finset.mem_compl.2 hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz' with rfl | rfl <;> simp
      have hax : squagMul S a x = y :=
        fourth_block_at hab_eq hac_eq hap8_eq (hx_not 0).symm
          (hx_not 1) (hx_not 2) (hx_not 3) (hx_not 4) (hx_not 5) (hx_not 6) (hcov _)
      have hbx : squagMul S b x = y :=
        fourth_block_at hba_eq hbc_eq h76 (hx_not 1).symm
          (hx_not 0) (hx_not 2) (hx_not 3) (hx_not 5) (hx_not 6) (hx_not 4) (by
            have h := hcov (squagMul S b x); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
      exact hab (hcancel_r x a b (hax.trans hbx.symm))
    -- Prove `p5 = squagMul S c p4` is distinct from all 8 points `a, b, p2, c, p6, p8, p4, p7`!
    have hp5_c : p5 ≠ c := (squagMul_mem_block S hp4_c.symm).1
    have hp5_p4 : p5 ≠ p4 := (squagMul_mem_block S hp4_c.symm).2.1
    have hp5_a : p5 ≠ a := fun h => hp4_p6 (by
      have := congrArg (squagMul S c) h; rw [squagMul_mul_left, squagMul_comm] at this; exact this)
    have hp5_p6 : p5 ≠ p6 := fun h => hp4_a (by
      have h' : squagMul S c p4 = squagMul S c a := by
        calc squagMul S c p4 = p5 := rfl
          _ = p6 := h
          _ = squagMul S a c := rfl
          _ = squagMul S c a := squagMul_comm S a c
      exact hcancel_l c p4 a h')
    have hp5_b : p5 ≠ b := fun h => hp4_p8 (by
      have := congrArg (squagMul S c) h; rw [squagMul_mul_left, squagMul_comm] at this; exact this)
    have hp5_p8 : p5 ≠ p8 := fun h => hp4_b (by
      have h' : squagMul S c p4 = squagMul S c b := by
        calc squagMul S c p4 = p5 := rfl
          _ = p8 := h
          _ = squagMul S b c := rfl
          _ = squagMul S c b := squagMul_comm S b c
      exact hcancel_l c p4 b h')
    have hp5_p7 : p5 ≠ p7 := fun h => hcb (hcancel_r p4 c b h)
    have hp5_p2 : p5 ≠ p2 := by
      intro h52
      let g8 : Fin 8 → Fin 9 := ![a, b, p2, c, p6, p8, p4, p7]
      have hg8_inj : Function.Injective g8 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g8] at hij ⊢ <;>
          first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
      let S8 : Finset (Fin 9) := Finset.univ.image g8
      have hS8_card : S8.card = 8 := by
        dsimp only [S8]; rw [Finset.card_image_of_injective _ hg8_inj, Finset.card_univ, Fintype.card_fin]
      have hcomp_card : (S8ᶜ : Finset (Fin 9)).card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hS8_card]
      obtain ⟨z, hcomp_eq⟩ := Finset.card_eq_one.1 hcomp_card
      have hcov : ∀ u : Fin 9, u ∈ ({a, b, p2, c, p6, p8, p4, p7, z} : Finset (Fin 9)) := by
        intro u
        by_cases hu : u ∈ S8
        · rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩
          fin_cases i <;> simp [g8]
        · have hu' : u ∈ ({z} : Finset (Fin 9)) := hcomp_eq ▸ Finset.mem_compl.2 hu
          rw [Finset.mem_singleton] at hu'; subst hu'; simp
      have ha7 : squagMul S a p7 = z :=
        fourth_block_at hab_eq hac_eq hap8_eq hp7_a.symm
          hp7_b hp7_p2 hp7_c hp7_p6 hp7_p8 hp7_p4 (hcov _)
      have hc7 : squagMul S c p7 = z :=
        fourth_block_at hca_eq hcb_eq h52
          hp7_c.symm hp7_a hp7_p6 hp7_b hp7_p8 hp7_p4 hp7_p2 (by
            have h := hcov (squagMul S c p7); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
      exact hca.symm (hcancel_r p7 a c (ha7.trans hc7.symm))
    -- Now `f := ![a, b, p2, c, p4, p5, p6, p7, p8]` is injective, hence a permutation `σ : Equiv.Perm (Fin 9)`!
    let f : Fin 9 → Fin 9 := ![a, b, p2, c, p4, p5, p6, p7, p8]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
        first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    let σ : Equiv.Perm (Fin 9) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    have hcov : ∀ z : Fin 9, z ∈ ({a, b, p2, c, p6, p8, p4, p7, p5} : Finset (Fin 9)) := by
      intro z
      obtain ⟨i, rfl⟩ := σ.surjective z
      fin_cases i <;> simp [σ, f]
    -- Derive the 6 forced lines by `fourth_block_at`!
    have hL_057 : squagMul S a p5 = p7 :=
      fourth_block_at hab_eq hac_eq hap8_eq hp5_a.symm
        hp5_b hp5_p2 hp5_c hp5_p6 hp5_p8 hp5_p4 (by
          have h := hcov (squagMul S a p5); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    have hL_156 : squagMul S b p5 = p6 :=
      fourth_block_at hba_eq hbc_eq hbp4_eq hp5_b.symm
        hp5_a hp5_p2 hp5_c hp5_p8 hp5_p4 hp5_p7 (by
          have h := hcov (squagMul S b p5); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    have hL_237 : squagMul S c p2 = p7 :=
      fourth_block_at hca_eq hcb_eq hcp4_eq hcab
        hp2_a hp6_p2.symm hp2_b hp8_p2.symm hp4_p2.symm hp5_p2.symm (by
          have h := hcov (squagMul S c p2); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    have hL_246 : squagMul S p4 p2 = p6 :=
      fourth_block_at hp4a_eq hp4b_eq hp4c_eq
        hp4_p2 hp2_a hp8_p2.symm hp2_b hp7_p2.symm hcab.symm hp5_p2.symm (by
          have h := hcov (squagMul S p4 p2); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    have hL_258 : squagMul S p2 p5 = p8 :=
      fourth_block_at hp2a_eq
        (show squagMul S p2 c = p7 by rw [squagMul_comm]; exact hL_237)
        (show squagMul S p2 p4 = p6 by rw [squagMul_comm]; exact hL_246)
        hp5_p2.symm hp5_a hp5_b hp5_c hp5_p7 hp5_p4 hp5_p6 (by
          have h := hcov (squagMul S p2 p5); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    have hL_678 : squagMul S p6 p7 = p8 :=
      fourth_block_at hp6a_eq
        (show squagMul S p6 b = p5 by rw [squagMul_comm, ← hL_156, squagMul_mul_left])
        (show squagMul S p6 p4 = p2 by rw [squagMul_comm, ← hL_246, squagMul_mul_left])
        hp7_p6.symm hp7_a hp7_c hp7_b hp5_p7.symm hp7_p4 hp7_p2 (by
          have h := hcov (squagMul S p6 p7); simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h|h|h|h|h|h|h|h|h <;> simp only [h, true_or, or_true])
    -- Every block of `relabel9 σ affinePlane` lies in `S.1`!
    have hblk_in : ∀ u v : Fin 9, u ≠ v → ({u, v, squagMul S u v} : Finset (Fin 9)) ∈ S.1 := by
      intro u v huv
      obtain ⟨hne1, hne2, bl, hbl, hu, hv, hw⟩ := squagMul_mem_block S huv
      have hsub : ({u, v, squagMul S u v} : Finset (Fin 9)) ⊆ bl := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, squagMul S u v} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hne1.symm]),
          Finset.card_insert_of_notMem (by simp [hne2.symm]), Finset.card_singleton]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [S.2.1 bl hbl, hcard3])
      rwa [heq]
    have hs0 : σ 0 = a := rfl
    have hs1 : σ 1 = b := rfl
    have hs2 : σ 2 = p2 := rfl
    have hs3 : σ 3 = c := rfl
    have hs4 : σ 4 = p4 := rfl
    have hs5 : σ 5 = p5 := rfl
    have hs6 : σ 6 = p6 := rfl
    have hs7 : σ 7 = p7 := rfl
    have hs8 : σ 8 = p8 := rfl
    have him3 : ∀ i j k : Fin 9, ({i, j, k} : Finset (Fin 9)).image σ = {σ i, σ j, σ k} := fun i j k => by
      simp [Finset.image_insert]
    have hsub_S : relabel9 σ affinePlane ⊆ S.1 := by
      intro bl hbl
      rcases Finset.mem_image.1 hbl with ⟨b₀, hb₀, rfl⟩
      simp only [affinePlane, Finset.mem_insert, Finset.mem_singleton] at hb₀
      rcases hb₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [him3, hs0, hs1, hs2]; exact hblk_in a b hab
      · rw [him3, hs3, hs4, hs5]; exact hblk_in c p4 hp4_c.symm
      · rw [him3, hs6, hs7, hs8, ← hL_678]; exact hblk_in p6 p7 hp7_p6.symm
      · rw [him3, hs0, hs3, hs6]; exact hblk_in a c hca.symm
      · rw [him3, hs1, hs4, hs7]; exact hblk_in b p4 hp4_b.symm
      · rw [him3, hs2, hs5, hs8, ← hL_258]; exact hblk_in p2 p5 hp5_p2.symm
      · rw [him3, hs0, hs4, hs8, Finset.pair_comm p4 p8]; exact hblk_in a p8 hp8_a.symm
      · rw [him3, hs1, hs5, hs6, ← hL_156]; exact hblk_in b p5 hp5_b.symm
      · rw [him3, hs2, hs3, hs7, ← hL_237, Finset.insert_comm p2 c]; exact hblk_in c p2 hcab
      · rw [him3, hs0, hs5, hs7, ← hL_057]; exact hblk_in a p5 hp5_a.symm
      · rw [him3, hs1, hs3, hs8]; exact hblk_in b c hcb.symm
      · rw [him3, hs2, hs4, hs6, ← hL_246, Finset.insert_comm p2 p4]; exact hblk_in p4 p2 hp4_p2
    have hrelabel_eq : relabel9 σ affinePlane = S.1 := by
      apply Finset.eq_of_subset_of_card_le hsub_S
      have hcard_S : S.1.card = 12 := by have := card_sts_six S; omega
      have hcard_rel : (relabel9 σ affinePlane).card = 12 := by
        have := card_sts_six ⟨relabel9 σ affinePlane, relabel9_isSTS σ affinePlane_isSTS⟩
        dsimp only at this
        omega
      omega
    refine ⟨⟨σ, hrelabel_eq⟩, ?_⟩
    rfl
  rw [← hFrame_card]
  exact Fintype.card_congr (Equiv.ofBijective toFrame ⟨hinj, hsurj⟩)

/-- **Exact count `stsCount 9 = 840`.** -/
theorem stsCount_nine : stsCount 9 = 840 := by
  -- Double-count pairs `(S : SteinerTripleSystem 9, σ : Equiv.Perm (Fin 9))` with `relabel9 σ affinePlane = S.1`!
  let Pairs := Σ S : SteinerTripleSystem 9, {σ : Equiv.Perm (Fin 9) // relabel9 σ affinePlane = S.1}
  have h1 : Fintype.card Pairs = stsCount 9 * 432 := by
    simp only [Pairs, Fintype.card_sigma, card_iso_nine, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, stsCount]
  have h2 : Fintype.card Pairs = (9 : ℕ).factorial := by
    let e : Pairs ≃ Equiv.Perm (Fin 9) :=
      { toFun := fun p => p.2.1
        invFun := fun σ => ⟨⟨relabel9 σ affinePlane, relabel9_isSTS σ affinePlane_isSTS⟩, ⟨σ, rfl⟩⟩
        left_inv := fun ⟨S, ⟨σ, hσ⟩⟩ => by
          rcases S with ⟨B, hB⟩
          dsimp only at hσ
          subst hσ
          rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  have hfact9 : (9 : ℕ).factorial = 362880 := by decide
  omega

end StsSubsystems.OrderNine

end
