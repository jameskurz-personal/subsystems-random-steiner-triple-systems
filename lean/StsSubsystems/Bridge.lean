module

public import Mathlib.Algebra.BigOperators.Field
public import StsSubsystems.OrderNine
public import StsSubsystems.UniversalEntropy
public import StsV4.Main
public import TdHost.Main

/-!
# Bridges between `PalomarStsSubsystems`, `StsV4`, and `TdHost` (Patch P4)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Establishes:
1. Exact equivalences between `PalomarStsSubsystems.SteinerTripleSystem n`,
   `PalomarStsV4.SteinerTripleSystem n`, and `PalomarTdHost.SteinerTripleSystem n`,
   identifying `stsCount`, `uProb`, `uExp`, and `containProb`.
2. Structural subsystem lemmas:
   - `subsystem_card_le_half`: every proper subsystem `W` of an `STS(n)` satisfies `2 * W.card + 1 ≤ n`.
   - `subsystem_card_odd_or_zero`: every subsystem `W` has `W.card = 0 ∨ W.card % 2 = 1`.
   - `Xge7_eq_X7_add_Xge9`: `Xge7 S = subsystemCount S 7 + Xge9 S` for all `n ≥ 8`.
   - `subsystemCount_seven_eq_X7`: `subsystemCount S 7 = StsV4.Host.Configurations.X₇ (toStsV4 S)`.
   - `subsystem_inter_nine_card`: distinct order-9 subsystems intersect in `0`, `1`, or `3` points.
3. Exact graph-complement bijection for `TD(K_n \ K_W)` and exact containment-sum formulas for
   `E[X_w]` and `E[X_9 (X_9 - 1)]`.
-/

@[expose] public section

namespace StsSubsystems.Bridge

open Finset Filter Topology Real PalomarStsSubsystems StsSubsystems.GreedyExtract
open scoped Classical

/-! ### 1. Exact type equivalences with `StsV4` and `TdHost` -/

/-- Equivalence between `PalomarStsSubsystems.SteinerTripleSystem n` and `PalomarStsV4.SteinerTripleSystem n`. -/
def equivStsV4 (n : ℕ) :
    PalomarStsSubsystems.SteinerTripleSystem n ≃ PalomarStsV4.SteinerTripleSystem n where
  toFun S := ⟨S.1, S.2⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PalomarStsSubsystems.SteinerTripleSystem n` and `PalomarTdHost.SteinerTripleSystem n`. -/
def equivTdHost (n : ℕ) :
    PalomarStsSubsystems.SteinerTripleSystem n ≃ PalomarTdHost.SteinerTripleSystem n where
  toFun S := ⟨S.1, S.2.1, fun _ _ _ _ _ _ hne => hne, fun u v hne => S.2.2 u v hne⟩
  invFun S := ⟨S.1, S.2.1, fun u v hne => S.2.2.2 u v hne⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma stsCount_eq_stsV4 (n : ℕ) :
    PalomarStsSubsystems.stsCount n = PalomarStsV4.stsCount n :=
  Fintype.card_congr (equivStsV4 n)

lemma stsCount_eq_tdHost (n : ℕ) :
    PalomarStsSubsystems.stsCount n = PalomarTdHost.stsCount n :=
  Fintype.card_congr (equivTdHost n)

lemma admissible_iff_stsV4 (n : ℕ) :
    PalomarStsSubsystems.Admissible n ↔ PalomarStsV4.Admissible n := Iff.rfl

lemma admissible_iff_tdHost (n : ℕ) :
    PalomarStsSubsystems.Admissible n ↔ PalomarTdHost.Admissible n := Iff.rfl

lemma orders_eq_stsV4 :
    PalomarStsSubsystems.orders = StsV4.Host.Configurations.orders := rfl

lemma stsCount_pos_of_admissible {n : ℕ} (hadm : Admissible n) : 0 < stsCount n := by
  rw [stsCount_eq_stsV4]
  exact StsV4.Existence.kirkman_existence n hadm

lemma uProb_eq_stsV4 {n : ℕ} (P : PalomarStsSubsystems.SteinerTripleSystem n → Prop) :
    PalomarStsSubsystems.uProb P =
      StsV4.Prob.Finite.uProb (fun S : PalomarStsV4.SteinerTripleSystem n => P ((equivStsV4 n).symm S)) := by
  unfold PalomarStsSubsystems.uProb StsV4.Prob.Finite.uProb
  rw [stsCount_eq_stsV4, PalomarStsV4.stsCount, Nat.card_eq_fintype_card]
  congr 1
  simp only [Finset.sum_boole]
  norm_cast
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv (equivStsV4 n) fun _ => Iff.rfl)

lemma uProb_contain_eq_tdHost {n : ℕ} (Q : Finset (Finset (Fin n))) :
    PalomarStsSubsystems.uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) =
      PalomarTdHost.containProb Q := by
  unfold PalomarStsSubsystems.uProb PalomarTdHost.containProb
  rw [stsCount_eq_tdHost]
  congr 1
  norm_cast
  exact Nat.card_congr (Equiv.subtypeEquiv (equivTdHost n) fun _ => Iff.rfl)

lemma repCount_eq_tdHost {n : ℕ} (Q : Finset (Finset (Fin n))) (v : Fin n) :
    PalomarStsSubsystems.repCount Q v = PalomarTdHost.repCount Q v := rfl

/-! ### 2. Structural subsystem lemmas -/

lemma isSubsystem_iff_closed {n : ℕ} (S : SteinerTripleSystem n) (W : Finset (Fin n)) :
    IsSubsystem S.1 W ↔ ∀ u ∈ W, ∀ v ∈ W, squagMul S u v ∈ W := by
  constructor
  · intro hW u hu v hv
    by_cases huv : u = v
    · subst huv; rwa [squagMul_self]
    · obtain ⟨b, hb, hub, hvb, hsub⟩ := hW u hu v hv huv
      obtain ⟨hne1, hne2, b', hb', hu', hv', hw'⟩ := squagMul_mem_block S huv
      have hbeq : b' = b := (S.2.2 u v huv).unique ⟨hb', hu', hv'⟩ ⟨hb, hub, hvb⟩
      exact hsub (hbeq ▸ hw')
  · exact isSubsystem_of_closed S

/-- Every proper subsystem `W` (`W.card < n`) of an `STS(n)` satisfies `2 * W.card + 1 ≤ n`. -/
lemma subsystem_card_le_half {n : ℕ} (S : SteinerTripleSystem n) {W : Finset (Fin n)}
    (hW : IsSubsystem S.1 W) (hproper : W.card < n) : 2 * W.card + 1 ≤ n := by
  have hcomp_ne : (Wᶜ : Finset (Fin n)).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := hcomp_ne
  rw [Finset.mem_compl] at hx
  have hclosed := (isSubsystem_iff_closed S W).1 hW
  -- Map `u ∈ W` to `squagMul S x u`, which lands in `Wᶜ \ {x}` injectively!
  have hmap : ∀ u ∈ W, squagMul S x u ∈ (Wᶜ).erase x := by
    intro u hu
    have hux : x ≠ u := fun h => hx (h ▸ hu)
    refine Finset.mem_erase.2 ⟨(squagMul_mem_block S hux).1, Finset.mem_compl.2 fun hin => ?_⟩
    have hxW := hclosed u hu (squagMul S x u) hin
    rw [squagMul_comm, squagMul_mul_right] at hxW
    exact hx hxW
  have hinj : Set.InjOn (fun u => squagMul S x u) (W : Set (Fin n)) := by
    intro u _ v _ h
    have := congrArg (squagMul S x) h
    simpa [squagMul_mul_left] using this
  have hle : W.card ≤ ((Wᶜ).erase x).card := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hx), Finset.card_compl, Fintype.card_fin] at hle
  omega

/-- The restriction of an `STS(n)` to a subsystem `W` is an `STS(|W|)` on `Fin |W|`. -/
noncomputable def restrictSubsystem {n : ℕ} (S : SteinerTripleSystem n) {W : Finset (Fin n)}
    (hW : IsSubsystem S.1 W) : SteinerTripleSystem W.card := by
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  exact ⟨(S.1.filter fun b => b ⊆ W).image fun b =>
      Finset.univ.filter fun i : Fin W.card => (e.symm i).1 ∈ b,
    ⟨fun b' hb' => by
      rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
      have hbS := (Finset.mem_filter.1 hb).1
      have hbW := (Finset.mem_filter.1 hb).2
      rw [← S.2.1 b hbS]
      refine Finset.card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.1 hi).2
      · intro i _ j _ h; exact e.symm.injective (Subtype.ext h)
      · intro x hx
        refine ⟨e ⟨x, hbW hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩,
    fun i j hij => by
      have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
      obtain ⟨b, hbS, hi, hj, hbW⟩ := hW (e.symm i).1 (e.symm i).2 (e.symm j).1 (e.symm j).2 hne
      refine ⟨Finset.univ.filter fun k : Fin W.card => (e.symm k).1 ∈ b,
        ⟨Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbW⟩, rfl⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
      rintro b' ⟨hb', hi', hj'⟩
      rcases Finset.mem_image.1 hb' with ⟨b₁, hb₁, rfl⟩
      have hb₁S := (Finset.mem_filter.1 hb₁).1
      have hi₁ := (Finset.mem_filter.1 hi').2
      have hj₁ := (Finset.mem_filter.1 hj').2
      have hbeq : b₁ = b := (S.2.2 (e.symm i).1 (e.symm j).1 hne).unique ⟨hb₁S, hi₁, hj₁⟩ ⟨hbS, hi, hj⟩
      rw [hbeq]⟩⟩

/-- Every subsystem `W` of an `STS(n)` has `W.card = 0 ∨ W.card % 2 = 1` (and `6 ∣ W.card * (W.card - 1)`). -/
lemma subsystem_card_admissible {n : ℕ} (S : SteinerTripleSystem n) {W : Finset (Fin n)}
    (hW : IsSubsystem S.1 W) :
    (W.card = 0 ∨ W.card % 2 = 1) ∧ 6 ∣ W.card * (W.card - 1) := by
  let Sw := restrictSubsystem S hW
  have h6 := card_sts_six Sw
  refine ⟨?_, ⟨Sw.1.card, by omega⟩⟩
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · exact Or.inl h0
  · right
    have hrep := repCount_sts Sw ⟨0, hpos⟩
    omega

/-- In particular, no STS has a subsystem of order `8`, so `Xge7 S = subsystemCount S 7 + Xge9 S`! -/
lemma Xge7_eq_X7_add_Xge9 {n : ℕ} (hn : 8 ≤ n) (S : SteinerTripleSystem n) :
    Xge7 S = subsystemCount S 7 + Xge9 S := by
  unfold Xge7 subsystemCount subsystemsOfOrder Xge9
  have hdisj : Disjoint
      ((Finset.univ.powersetCard 7).filter (IsSubsystem S.1))
      (Finset.univ.filter fun W : Finset (Fin n) => 9 ≤ W.card ∧ W.card < n ∧ IsSubsystem S.1 W) := by
    rw [Finset.disjoint_left]
    intro W h1 h2
    have c1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h1).1).2
    have c2 := (Finset.mem_filter.1 h2).2.1
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext W
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨h7, hlt, hsub⟩
    have hodd := (subsystem_card_admissible S hsub).1
    rcases eq_or_lt_of_le h7 with heq | hgt
    · exact Or.inl ⟨heq.symm, hsub⟩
    · have hne8 : W.card ≠ 8 := by omega
      exact Or.inr ⟨by omega, hlt, hsub⟩
  · rintro (⟨h7, hsub⟩ | ⟨h9, hlt, hsub⟩)
    · exact ⟨by omega, by omega, hsub⟩
    · exact ⟨by omega, hlt, hsub⟩

/-- `subsystemCount S 7` agrees identically with `StsV4.Host.Configurations.X₇ (equivStsV4 n S)`. -/
lemma subsystemCount_seven_eq_X7 {n : ℕ} (S : SteinerTripleSystem n) :
    subsystemCount S 7 = StsV4.Host.Configurations.X₇ (equivStsV4 n S) := by
  have hX7 : StsV4.Host.Configurations.X₇ (equivStsV4 n S) =
      (Finset.univ.filter fun P : Finset (Finset (Fin n)) =>
        StsV4.Host.Configurations.IsFanoSubsystem P (equivStsV4 n S).1).card :=
    StsV4.Host.Configurations.X₇_eq (equivStsV4 n S)
  rw [hX7]
  unfold subsystemCount subsystemsOfOrder
  -- Biject `W ∈ (univ.powersetCard 7).filter (IsSubsystem S.1)` with `P = S.1.filter (· ⊆ W)`!
  refine Finset.card_bij (fun W _ => S.1.filter fun b => b ⊆ W) ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_filter] at hW ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [StsV4.Host.Configurations.fano_iff]
    have hcard7 : W.card = 7 := (Finset.mem_powersetCard.1 hW.1).2
    have hsub : IsSubsystem S.1 W := hW.2
    refine ⟨Finset.filter_subset _ _, ?_⟩
    let eW : Fin 7 ≃ {x : Fin n // x ∈ W} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard7])).symm
    let e : Fin 7 ↪ Fin n := ⟨fun i => (eW i).1, fun i j h => eW.injective (Subtype.ext h)⟩
    let S7 : PalomarStsV4.SteinerTripleSystem 7 :=
      equivStsV4 7 (by
        have := restrictSubsystem S hsub
        exact ⟨(S.1.filter fun b => b ⊆ W).image fun b =>
            Finset.univ.filter fun i : Fin 7 => e i ∈ b,
          ⟨fun b' hb' => by
            rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
            have hbS := (Finset.mem_filter.1 hb).1
            have hbW := (Finset.mem_filter.1 hb).2
            rw [← S.2.1 b hbS]
            refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.1 hi).2
            · intro i _ j _ h; exact e.injective h
            · intro x hx
              have hex : e (eW.symm ⟨x, hbW hx⟩) = x := by
                change (eW (eW.symm ⟨x, hbW hx⟩)).1 = x; simp
              refine ⟨eW.symm ⟨x, hbW hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hex]⟩, hex⟩,
          fun i j hij => by
            have hne : e i ≠ e j := e.injective.ne hij
            obtain ⟨b, hbS, hi, hj, hbW⟩ := hsub (e i) (eW i).2 (e j) (eW j).2 hne
            refine ⟨Finset.univ.filter fun k : Fin 7 => e k ∈ b,
              ⟨Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbW⟩, rfl⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
            rintro b' ⟨hb', hi', hj'⟩
            rcases Finset.mem_image.1 hb' with ⟨b₁, hb₁, rfl⟩
            have hbeq : b₁ = b := (S.2.2 (e i) (e j) hne).unique
              ⟨(Finset.mem_filter.1 hb₁).1, (Finset.mem_filter.1 hi').2, (Finset.mem_filter.1 hj').2⟩
              ⟨hbS, hi, hj⟩
            rw [hbeq]⟩⟩)
    refine ⟨S7, e, ?_⟩
    -- Show `StsV4.Host.Configurations.copy S7.1 e = S.1.filter (· ⊆ W)`!
    have hS7_val : S7.1 = (S.1.filter fun b => b ⊆ W).image (fun b => Finset.univ.filter fun i : Fin 7 => e i ∈ b) := rfl
    rw [hS7_val]
    ext b
    simp only [StsV4.Host.Configurations.in_copy, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b₀, ⟨b₁, ⟨hb₁S, hb₁W⟩, rfl⟩, rfl⟩
      have hmap_eq : (Finset.univ.filter fun i : Fin 7 => e i ∈ b₁).map e = b₁ := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ?_⟩
        have hex : e (eW.symm ⟨x, hb₁W hx⟩) = x := by
          change (eW (eW.symm ⟨x, hb₁W hx⟩)).1 = x; simp
        exact ⟨eW.symm ⟨x, hb₁W hx⟩, by rwa [hex], hex⟩
      rw [hmap_eq]
      exact ⟨hb₁S, hb₁W⟩
    · rintro ⟨hbS, hbW⟩
      refine ⟨Finset.univ.filter fun i : Fin 7 => e i ∈ b,
        ⟨b, ⟨hbS, hbW⟩, rfl⟩, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ?_⟩
      have hex : e (eW.symm ⟨x, hbW hx⟩) = x := by
        change (eW (eW.symm ⟨x, hbW hx⟩)).1 = x; simp
      exact ⟨eW.symm ⟨x, hbW hx⟩, by rwa [hex], hex⟩
  · intro W₁ hW₁ W₂ hW₂ heq
    -- Recover `W` as the biUnion of all blocks in `S.1.filter (· ⊆ W)` (since `|W| = 7 ≥ 2`, every point of `W` is covered)!
    have hrec : ∀ W : Finset (Fin n), W ∈ (Finset.univ.powersetCard 7).filter (IsSubsystem S.1) →
        (S.1.filter fun b => b ⊆ W).biUnion id = W := by
      intro W hW
      have hcard7 : W.card = 7 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hW).1).2
      have hsub := (Finset.mem_filter.1 hW).2
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
      constructor
      · rintro ⟨b, ⟨_, hbW⟩, hxb⟩; exact hbW hxb
      · intro hxW
        obtain ⟨y, hyW, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < W.card) x
        obtain ⟨b, hbS, hx, _, hbW⟩ := hsub x hxW y hyW hyx.symm
        exact ⟨b, ⟨hbS, hbW⟩, hx⟩
    rw [← hrec W₁ hW₁, ← hrec W₂ hW₂, heq]
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hPS, S7, e, rfl⟩ := StsV4.Host.Configurations.fano_iff.1 hP.2
    let W : Finset (Fin n) := Finset.univ.image e
    have hWcard : W.card = 7 := by
      dsimp only [W]; rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hWsub : IsSubsystem S.1 W := by
      intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => huv (congrArg e h)
      obtain ⟨b₀, ⟨hb₀, hi, hj⟩, _⟩ := S7.2.2 i j hij
      refine ⟨b₀.map e, hPS (StsV4.Host.Configurations.in_copy.2 ⟨b₀, hb₀, rfl⟩),
        Finset.mem_map.2 ⟨i, hi, rfl⟩, Finset.mem_map.2 ⟨j, hj, rfl⟩, fun x hx => ?_⟩
      rcases Finset.mem_map.1 hx with ⟨k, _, rfl⟩
      exact Finset.mem_image_of_mem e (Finset.mem_univ k)
    refine ⟨W, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hWcard⟩, hWsub⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      have hbS : b ∈ S.1 := (Finset.mem_filter.1 hb).1
      have hbW : b ⊆ W := (Finset.mem_filter.1 hb).2
      have hcard3 : b.card = 3 := S.2.1 b hbS
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < b.card)
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < b.card) u
      rcases Finset.mem_image.1 (hbW hu) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 (hbW hv) with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hvu (congrArg e h).symm
      obtain ⟨b₀, ⟨hb₀, hi, hj⟩, _⟩ := S7.2.2 i j hij
      have hbeq : b = b₀.map e := (S.2.2 (e i) (e j) (e.injective.ne hij)).unique
        ⟨hbS, hu, hv⟩ ⟨hPS (StsV4.Host.Configurations.in_copy.2 ⟨b₀, hb₀, rfl⟩),
          Finset.mem_map.2 ⟨i, hi, rfl⟩, Finset.mem_map.2 ⟨j, hj, rfl⟩⟩
      rw [hbeq]
      exact StsV4.Host.Configurations.in_copy.2 ⟨b₀, hb₀, rfl⟩
    · refine Finset.card_le_card fun b hb => Finset.mem_filter.2 ⟨hPS hb, fun x hx => ?_⟩
      rcases StsV4.Host.Configurations.in_copy.1 hb with ⟨b₀, _, rfl⟩
      rcases Finset.mem_map.1 hx with ⟨k, _, rfl⟩
      exact Finset.mem_image_of_mem e (Finset.mem_univ k)

/-- The intersection of two subsystems is a subsystem. -/
lemma subsystem_inter {n : ℕ} (S : SteinerTripleSystem n) {W₁ W₂ : Finset (Fin n)}
    (h₁ : IsSubsystem S.1 W₁) (h₂ : IsSubsystem S.1 W₂) : IsSubsystem S.1 (W₁ ∩ W₂) := by
  intro u hu v hv huv
  rw [Finset.mem_inter] at hu hv
  obtain ⟨b₁, hb₁, hu₁, hv₁, hsub₁⟩ := h₁ u hu.1 v hv.1 huv
  obtain ⟨b₂, hb₂, hu₂, hv₂, hsub₂⟩ := h₂ u hu.2 v hv.2 huv
  have hbeq : b₁ = b₂ := (S.2.2 u v huv).unique ⟨hb₁, hu₁, hv₁⟩ ⟨hb₂, hu₂, hv₂⟩
  exact ⟨b₁, hb₁, hu₁, hv₁, Finset.subset_inter hsub₁ (hbeq ▸ hsub₂)⟩

/-- Two distinct order-9 subsystems intersect in `0`, `1`, or `3` points! -/
lemma subsystem_inter_nine_card {n : ℕ} (S : SteinerTripleSystem n) {W₁ W₂ : Finset (Fin n)}
    (h₁ : IsSubsystem S.1 W₁) (h₂ : IsSubsystem S.1 W₂)
    (hc₁ : W₁.card = 9) (hc₂ : W₂.card = 9) (hne : W₁ ≠ W₂) :
    (W₁ ∩ W₂).card = 0 ∨ (W₁ ∩ W₂).card = 1 ∨ (W₁ ∩ W₂).card = 3 := by
  have hinter := subsystem_inter S h₁ h₂
  have hlt : (W₁ ∩ W₂).card < 9 := by
    by_contra hge
    have hle : (W₁ ∩ W₂).card ≤ W₁.card := Finset.card_le_card Finset.inter_subset_left
    have heq1 : W₁ ∩ W₂ = W₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : W₁ ∩ W₂ = W₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  -- Transfer `W₁ ∩ W₂` inside `restrictSubsystem S h₁` (an STS(9)) to get `2 * |W₁ ∩ W₂| + 1 ≤ 9`!
  let e : {x : Fin n // x ∈ W₁} ≃ Fin W₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe W₁)
  let I : Finset (Fin W₁.card) := Finset.univ.filter fun i => (e.symm i).1 ∈ W₂
  have hI_card : I.card = (W₁ ∩ W₂).card := by
    refine Finset.card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_inter.2 ⟨(e.symm i).2, (Finset.mem_filter.1 hi).2⟩
    · intro i _ j _ h; exact e.symm.injective (Subtype.ext h)
    · intro x hx
      rw [Finset.mem_inter] at hx
      exact ⟨e ⟨x, hx.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx.2⟩, by simp⟩
  have hI_sub : IsSubsystem (restrictSubsystem S h₁).1 I := by
    intro i hi j hj hij
    have hne_ij : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
    obtain ⟨b, hbS, hi', hj', hbI⟩ := hinter (e.symm i).1 (Finset.mem_inter.2 ⟨(e.symm i).2, (Finset.mem_filter.1 hi).2⟩)
      (e.symm j).1 (Finset.mem_inter.2 ⟨(e.symm j).2, (Finset.mem_filter.1 hj).2⟩) hne_ij
    refine ⟨Finset.univ.filter fun k : Fin W₁.card => (e.symm k).1 ∈ b,
      Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbI.trans Finset.inter_subset_left⟩, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩, ?_⟩
    intro k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 (hbI (Finset.mem_filter.1 hk).2)).2⟩
  have hhalf := subsystem_card_le_half (restrictSubsystem S h₁) hI_sub (by omega)
  have hodd := (subsystem_card_admissible S hinter).1
  omega

/-! ### 3. Exact graph complement `K_n \ K_W` and factorization of `E[X_w]` -/

/-- The graph `K_n \ K_W`: all edges of `K_n` except those with both endpoints in `W`. -/
def completeMinus {n : ℕ} (W : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬(u ∈ W ∧ v ∈ W)
  symm := ⟨fun _ _ ⟨hne, hnot⟩ => ⟨hne.symm, fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact factorization: for any fixed `w`-subset `W ⊆ Fin n`, the number of `STS(n)` systems `S`
for which `W` is a subsystem equals `stsCount w * tdCount (completeMinus W)`. -/
lemma card_sts_with_subsystem {n w : ℕ} (W : Finset (Fin n)) (hW : W.card = w) :
    Nat.card {S : SteinerTripleSystem n // IsSubsystem S.1 W} =
      stsCount w * tdCount (completeMinus W) := by
  let eW : {x : Fin n // x ∈ W} ≃ Fin w := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  -- Biject `{S // IsSubsystem S.1 W}` with `SteinerTripleSystem w × TriangleDecomp (completeMinus W)`!
  -- Forward map: `S ↦ (restrict W, S.1.filter (fun b => ¬b ⊆ W))`!
  let toProd : {S : SteinerTripleSystem n // IsSubsystem S.1 W} →
      SteinerTripleSystem w × TriangleDecomp (completeMinus W) := fun ⟨S, hsub⟩ =>
    (⟨(S.1.filter fun b => b ⊆ W).image fun b => Finset.univ.filter fun i : Fin w => (eW.symm i).1 ∈ b,
      ⟨fun b' hb' => by
        rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
        have hbS := (Finset.mem_filter.1 hb).1
        have hbW := (Finset.mem_filter.1 hb).2
        rw [← S.2.1 b hbS]
        refine Finset.card_bij (fun i _ => (eW.symm i).1) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.1 hi).2
        · intro i _ j _ h; exact eW.symm.injective (Subtype.ext h)
        · intro x hx
          exact ⟨eW ⟨x, hbW hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩,
      fun i j hij => by
        have hne : (eW.symm i).1 ≠ (eW.symm j).1 := fun h => hij (eW.symm.injective (Subtype.ext h))
        obtain ⟨b, hbS, hi, hj, hbW⟩ := hsub (eW.symm i).1 (eW.symm i).2 (eW.symm j).1 (eW.symm j).2 hne
        refine ⟨Finset.univ.filter fun k : Fin w => (eW.symm k).1 ∈ b,
          ⟨Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbS, hbW⟩, rfl⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, ?_⟩
        rintro b' ⟨hb', hi', hj'⟩
        rcases Finset.mem_image.1 hb' with ⟨b₁, hb₁, rfl⟩
        have hbeq : b₁ = b := (S.2.2 (eW.symm i).1 (eW.symm j).1 hne).unique
          ⟨(Finset.mem_filter.1 hb₁).1, (Finset.mem_filter.1 hi').2, (Finset.mem_filter.1 hj').2⟩
          ⟨hbS, hi, hj⟩
        rw [hbeq]⟩⟩,
    ⟨S.1.filter fun b => ¬b ⊆ W,
      ⟨fun b hb => S.2.1 b (Finset.mem_filter.1 hb).1,
       fun b hb u hu v hv huv => ⟨huv, fun ⟨huW, hvW⟩ => by
         have hbS := (Finset.mem_filter.1 hb).1
         have hnotW := (Finset.mem_filter.1 hb).2
         obtain ⟨b', hb'S, hu', hv', hb'W⟩ := hsub u huW v hvW huv
         have hbeq : b = b' := (S.2.2 u v huv).unique ⟨hbS, hu, hv⟩ ⟨hb'S, hu', hv'⟩
         exact hnotW (hbeq ▸ hb'W)⟩,
       fun u v ⟨huv, hnotW⟩ => by
         obtain ⟨b, ⟨hbS, hu, hv⟩, huniq⟩ := S.2.2 u v huv
         have hb_not : ¬b ⊆ W := fun hsubW => hnotW ⟨hsubW hu, hsubW hv⟩
         exact ⟨b, ⟨Finset.mem_filter.2 ⟨hbS, hb_not⟩, hu, hv⟩,
           fun b' ⟨hb', hu', hv'⟩ => huniq b' ⟨(Finset.mem_filter.1 hb').1, hu', hv'⟩⟩⟩⟩)
  -- Inverse map: `(Sw, T) ↦ (embed Sw) ∪ T`!
  let embedW : Finset (Finset (Fin w)) → Finset (Finset (Fin n)) := fun B =>
    B.image fun b => b.image fun i => (eW.symm i).1
  let ofProd : SteinerTripleSystem w × TriangleDecomp (completeMinus W) →
      {S : SteinerTripleSystem n // IsSubsystem S.1 W} := fun ⟨Sw, T⟩ =>
    ⟨⟨embedW Sw.1 ∪ T.1,
      ⟨fun b hb => by
        rcases Finset.mem_union.1 hb with hb1 | hb2
        · rcases Finset.mem_image.1 hb1 with ⟨b₀, hb₀, rfl⟩
          rw [Finset.card_image_of_injective _ (fun i j h => eW.symm.injective (Subtype.ext h)), Sw.2.1 b₀ hb₀]
        · exact T.2.1 b hb2,
       fun u v huv => by
        by_cases hboth : u ∈ W ∧ v ∈ W
        · obtain ⟨b₀, ⟨hb₀, hi, hj⟩, huniq⟩ := Sw.2.2 (eW ⟨u, hboth.1⟩) (eW ⟨v, hboth.2⟩)
            (fun h => huv (congrArg Subtype.val (eW.injective h)))
          refine ⟨b₀.image fun i => (eW.symm i).1,
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb₀),
             Finset.mem_image.2 ⟨eW ⟨u, hboth.1⟩, hi, by simp⟩,
             Finset.mem_image.2 ⟨eW ⟨v, hboth.2⟩, hj, by simp⟩⟩, ?_⟩
          rintro b ⟨hb, hu, hv⟩
          rcases Finset.mem_union.1 hb with hb1 | hb2
          · rcases Finset.mem_image.1 hb1 with ⟨b₁, hb₁, rfl⟩
            rcases Finset.mem_image.1 hu with ⟨i, hi', hiu⟩
            rcases Finset.mem_image.1 hv with ⟨j, hj', hjv⟩
            have hi_eq : i = eW ⟨u, hboth.1⟩ := eW.symm.injective (Subtype.ext (by simpa using hiu))
            have hj_eq : j = eW ⟨v, hboth.2⟩ := eW.symm.injective (Subtype.ext (by simpa using hjv))
            rw [huniq b₁ ⟨hb₁, hi_eq ▸ hi', hj_eq ▸ hj'⟩]
          · exact absurd hboth (T.2.2.1 b hb2 u hu v hv huv).2
        · obtain ⟨b, ⟨hbT, hu, hv⟩, huniq⟩ := T.2.2.2 u v ⟨huv, hboth⟩
          refine ⟨b, ⟨Finset.mem_union_right _ hbT, hu, hv⟩, ?_⟩
          rintro b' ⟨hb', hu', hv'⟩
          rcases Finset.mem_union.1 hb' with hb1 | hb2
          · rcases Finset.mem_image.1 hb1 with ⟨b₁, _, rfl⟩
            rcases Finset.mem_image.1 hu' with ⟨i, _, rfl⟩
            rcases Finset.mem_image.1 hv' with ⟨j, _, rfl⟩
            exact absurd ⟨(eW.symm i).2, (eW.symm j).2⟩ hboth
          · exact huniq b' ⟨hb2, hu', hv'⟩⟩⟩,
    fun u hu v hv huv => by
      obtain ⟨b₀, ⟨hb₀, hi, hj⟩, _⟩ := Sw.2.2 (eW ⟨u, hu⟩) (eW ⟨v, hv⟩)
        (fun h => huv (congrArg Subtype.val (eW.injective h)))
      refine ⟨b₀.image fun i => (eW.symm i).1,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb₀),
        Finset.mem_image.2 ⟨eW ⟨u, hu⟩, hi, by simp⟩,
        Finset.mem_image.2 ⟨eW ⟨v, hv⟩, hj, by simp⟩, ?_⟩
      intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact (eW.symm k).2⟩
  have hleft : ∀ x, ofProd (toProd x) = x := by
    rintro ⟨⟨B, hB⟩, hsub⟩
    apply Subtype.ext; apply Subtype.ext
    ext b
    simp only [ofProd, toProd, embedW, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨b₀, ⟨b₁, ⟨hb₁, hb₁W⟩, rfl⟩, rfl⟩ | ⟨hb, _⟩)
      · have heq : (Finset.univ.filter fun i : Fin w => (eW.symm i).1 ∈ b₁).image (fun i => (eW.symm i).1) = b₁ := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨eW ⟨x, hb₁W hx⟩, by simpa using hx, by simp⟩⟩
        rwa [heq]
      · exact hb
    · intro hb
      by_cases hbW : b ⊆ W
      · left
        refine ⟨Finset.univ.filter fun i : Fin w => (eW.symm i).1 ∈ b, ⟨b, ⟨hb, hbW⟩, rfl⟩, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨eW ⟨x, hbW hx⟩, by simpa using hx, by simp⟩⟩
      · exact Or.inr ⟨hb, hbW⟩
  have hright : ∀ y, toProd (ofProd y) = y := by
    rintro ⟨⟨Bw, hBw⟩, ⟨Bt, hBt⟩⟩
    have hnot_in_W : ∀ b ∈ Bt, ¬b ⊆ W := by
      intro b hb hsubW
      have hc3 := hBt.1 b hb
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < b.card)
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < b.card) u
      exact (hBt.2.1 b hb u hu v hv hvu.symm).2 ⟨hsubW hu, hsubW hv⟩
    apply Prod.ext
    · apply Subtype.ext; ext b₀
      simp only [toProd, ofProd, embedW, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨b, ⟨⟨b₁, hb₁, rfl⟩ | hb₂, hbW⟩, rfl⟩
        · have heq : (Finset.univ.filter fun i : Fin w => (eW.symm i).1 ∈ b₁.image fun j => (eW.symm j).1) = b₁ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun ⟨j, hj, hji⟩ => by
              have := eW.symm.injective (Subtype.ext hji); subst this; exact hj,
              fun hi => ⟨i, hi, rfl⟩⟩
          rwa [heq]
        · exact absurd hbW (hnot_in_W b hb₂)
      · intro hb₀
        refine ⟨b₀.image fun i => (eW.symm i).1,
          ⟨Or.inl ⟨b₀, hb₀, rfl⟩, fun x hx => by rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact (eW.symm i).2⟩, ?_⟩
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
          have := eW.symm.injective (Subtype.ext hji); subst this; exact hj,
          fun hi => ⟨i, hi, rfl⟩⟩
    · apply Subtype.ext; ext b
      simp only [toProd, ofProd, embedW, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨b₁, _, rfl⟩ | hb, hnotW⟩
        · exact absurd (fun x hx => by rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact (eW.symm i).2) hnotW
        · exact hb
      · intro hb; exact ⟨Or.inr hb, hnot_in_W b hb⟩
  have e : {S : SteinerTripleSystem n // IsSubsystem S.1 W} ≃
      SteinerTripleSystem w × TriangleDecomp (completeMinus W) :=
    ⟨toProd, ofProd, hleft, hright⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  rfl

/-- Linearity of expectation for `subsystemCount S w`:
`uExp (fun S => (subsystemCount S w : ℝ)) = ∑ W ∈ univ.powersetCard w, uProb (fun S => IsSubsystem S.1 W)`. -/
lemma uExp_subsystemCount {n w : ℕ} :
    uExp (fun S : SteinerTripleSystem n => (subsystemCount S w : ℝ)) =
      ∑ W ∈ Finset.univ.powersetCard w, uProb (fun S : SteinerTripleSystem n => IsSubsystem S.1 W) := by
  unfold uExp uProb subsystemCount subsystemsOfOrder
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun W _ => ?_
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end StsSubsystems.Bridge

end
