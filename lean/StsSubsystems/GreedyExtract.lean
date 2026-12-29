module

public import StsSubsystems.PalomarDefs

/-!
# Deterministic greedy sub-packing extraction (Lemma 3) and algebraic simplicity reduction (Patch P2)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves two completely self-contained combinatorial theorems:
1. **Lemma 3 (`greedy_subpacking_extraction`)**: Every Steiner triple system `S` of order `w ≥ 7`
   and every `1 ≤ r ≤ (w - 1) / 2` admits a sub-packing `Q ⊆ S.1` with `Q.card = w * r / 12` and
   `repCount Q v ≤ r` for every `v : Fin w`.
2. **Algebraic simplicity reduction (`not_simple_implies_Xge9_pos`)**: For every admissible `n ≥ 27`,
   every non-simple Steiner triple system `S` on `Fin n` contains a proper subsystem of order at
   least `9` (`1 ≤ Xge9 S`).
-/

@[expose] public section

namespace StsSubsystems.GreedyExtract

open Finset PalomarStsSubsystems

/-! ### Basic counting identities for Steiner triple systems -/

lemma repCount_sts {w : ℕ} (S : SteinerTripleSystem w) (v : Fin w) :
    2 * repCount S.1 v = w - 1 := by
  unfold repCount
  -- Every u ≠ v lies in a unique block b ∈ S.1 containing v; each such block contains 2 points ≠ v.
  have h1 : ∑ b ∈ S.1.filter (fun b => v ∈ b), (b.erase v).card =
      (Finset.univ.erase v).card := by
    have hbi : (S.1.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v) = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨_, _, huv, _⟩; exact huv
      · intro huv
        obtain ⟨b, ⟨hb, hv, hu⟩, _⟩ := S.2.2 v u huv.symm
        exact ⟨b, ⟨hb, hv⟩, huv, hu⟩
    rw [← hbi, Finset.card_biUnion]
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint (b₁.erase v) (b₂.erase v)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Finset.mem_erase] at hu₁ hu₂
    rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    have huniq := (S.2.2 v u hu₁.1.symm).unique ⟨hb₁.1, hb₁.2, hu₁.2⟩ ⟨hb₂.1, hb₂.2, hu₂.2⟩
    exact hne huniq
  have h2 : ∑ b ∈ S.1.filter (fun b => v ∈ b), (b.erase v).card =
      2 * (S.1.filter (fun b => v ∈ b)).card := by
    have hconst : ∀ b ∈ S.1.filter (fun b => v ∈ b), (b.erase v).card = 2 := by
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [Finset.card_erase_of_mem hb.2, S.2.1 b hb.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1
  exact h1

lemma sum_repCount {w : ℕ} (Q : Finset (Finset (Fin w))) (h3 : ∀ b ∈ Q, b.card = 3) :
    ∑ v : Fin w, repCount Q v = 3 * Q.card := by
  unfold repCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ Q, ∑ v : Fin w, (if v ∈ b then 1 else 0) = 3 := by
    intro b hb
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun v : Fin w => v ∈ b) = b := by ext x; simp
    rw [this, h3 b hb]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_sts_six {w : ℕ} (S : SteinerTripleSystem w) : 6 * S.1.card = w * (w - 1) := by
  have hsum := sum_repCount S.1 S.2.1
  have h2 : 2 * ∑ v : Fin w, repCount S.1 v = ∑ v : Fin w, 2 * repCount S.1 v := by
    rw [Finset.mul_sum]
  rw [hsum] at h2
  have h3 : ∑ v : Fin w, 2 * repCount S.1 v = ∑ _v : Fin w, (w - 1) :=
    Finset.sum_congr rfl fun v _ => repCount_sts S v
  rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-! ### Lemma 3: Deterministic greedy sub-packing extraction -/

/-- **Lemma 3.** Every `STS(w)` (`w ≥ 7`) and every `1 ≤ r ≤ (w - 1) / 2` contains a sub-packing
`Q ⊆ S.1` with `Q.card = w * r / 12` and `repCount Q v ≤ r` for every `v : Fin w`. -/
theorem greedy_subpacking_extraction {w : ℕ} (_hw : 7 ≤ w) (S : SteinerTripleSystem w)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ w - 1) :
    ∃ Q : Finset (Finset (Fin w)), Q ⊆ S.1 ∧ Q.card = w * r / 12 ∧ ∀ v, repCount Q v ≤ r := by
  -- Pick a maximal subset Q ⊆ S.1 with ∀ v, repCount Q v ≤ r!
  let valid : Finset (Finset (Finset (Fin w))) :=
    S.1.powerset.filter fun Q => ∀ v, repCount Q v ≤ r
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), fun v => ?_⟩⟩
    simp [repCount]
  obtain ⟨Q, hQmem, hQmax⟩ := Finset.exists_max_image valid Finset.card hne
  have hQsub : Q ⊆ S.1 := Finset.mem_powerset.1 (Finset.mem_filter.1 hQmem).1
  have hQdeg : ∀ v, repCount Q v ≤ r := (Finset.mem_filter.1 hQmem).2
  -- Define saturated vertices S_sat = {v | repCount Q v = r}
  let Ssat : Finset (Fin w) := Finset.univ.filter fun v => repCount Q v = r
  -- 1. r * |Ssat| ≤ 3 * |Q|
  have hsat_le : r * Ssat.card ≤ 3 * Q.card := by
    calc r * Ssat.card = ∑ _v ∈ Ssat, r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v ∈ Ssat, repCount Q v := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2.symm
      _ ≤ ∑ v : Fin w, repCount Q v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 3 * Q.card := sum_repCount Q (fun b hb => S.2.1 b (hQsub hb))
  -- 2. Every block b ∈ S.1 \ Q contains at least one vertex of Ssat (by maximality of Q!)
  have hcover : S.1 \ Q ⊆ Ssat.biUnion (fun v => S.1.filter (fun b => v ∈ b)) := by
    intro b hb
    rw [Finset.mem_sdiff] at hb
    by_contra hnot
    have hlt : ∀ v ∈ b, repCount Q v < r := by
      intro v hv
      have hle := hQdeg v
      have hne_r : repCount Q v ≠ r := by
        intro heq
        apply hnot
        exact Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩,
          Finset.mem_filter.2 ⟨hb.1, hv⟩⟩
      omega
    have hQ'mem : insert b Q ∈ valid := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hb.1 hQsub), fun v => ?_⟩
      unfold repCount
      rw [Finset.filter_insert]
      split_ifs with hv
      · rw [Finset.card_insert_of_notMem (fun hm => hb.2 (Finset.mem_filter.1 hm).1)]
        have := hlt v hv
        unfold repCount at this
        omega
      · exact hQdeg v
    have hcard_le := hQmax (insert b Q) hQ'mem
    rw [Finset.card_insert_of_notMem hb.2] at hcard_le
    omega
  -- 3. Count |S.1 \ Q| ≤ |Ssat| * ((w - 1) / 2)
  have hrem_le : 2 * (S.1.card - Q.card) ≤ Ssat.card * (w - 1) := by
    have h1 : (S.1 \ Q).card ≤ ∑ v ∈ Ssat, repCount S.1 v :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [Finset.card_sdiff_of_subset hQsub] at h1
    have h2 : 2 * ∑ v ∈ Ssat, repCount S.1 v = Ssat.card * (w - 1) := by
      rw [Finset.mul_sum]
      have h3 := Finset.sum_congr rfl fun v (_ : v ∈ Ssat) => repCount_sts S v
      rw [h3, Finset.sum_const, smul_eq_mul]
    omega
  -- 4. Combine: 6 * |S.1| = w(w-1), so r * w * (w - 1) ≤ (6 * r + 9 * (w - 1)) * |Q| ≤ 12 * (w - 1) * |Q|!
  have hS6 := card_sts_six S
  have hQ_le_S : Q.card ≤ S.1.card := Finset.card_le_card hQsub
  have hkey : w * r ≤ 12 * Q.card := by
    have hA : 2 * r * (S.1.card - Q.card) ≤ (r * Ssat.card) * (w - 1) := by
      calc 2 * r * (S.1.card - Q.card) = r * (2 * (S.1.card - Q.card)) := by ring
        _ ≤ r * (Ssat.card * (w - 1)) := Nat.mul_le_mul_left r hrem_le
        _ = (r * Ssat.card) * (w - 1) := by ring
    have hB : (r * Ssat.card) * (w - 1) ≤ (3 * Q.card) * (w - 1) :=
      Nat.mul_le_mul_right (w - 1) hsat_le
    have hC : 6 * r * (S.1.card - Q.card) ≤ 9 * Q.card * (w - 1) := by nlinarith
    have hD : r * (w * (w - 1)) ≤ (6 * r + 9 * (w - 1)) * Q.card := by
      have : 6 * r * S.1.card = 6 * r * (S.1.card - Q.card) + 6 * r * Q.card := by
        zify [hQ_le_S]; ring
      nlinarith
    have hE : (6 * r + 9 * (w - 1)) * Q.card ≤ (12 * (w - 1)) * Q.card := by
      have : 6 * r + 9 * (w - 1) ≤ 12 * (w - 1) := by omega
      exact Nat.mul_le_mul_right Q.card this
    have hF : (w * r) * (w - 1) ≤ (12 * Q.card) * (w - 1) := by nlinarith
    have hw1 : 0 < w - 1 := by omega
    exact Nat.le_of_mul_le_mul_right hF hw1
  have hQge : w * r / 12 ≤ Q.card := by omega
  obtain ⟨Q₀, hQ₀sub, hQ₀card⟩ := Finset.exists_subset_card_eq hQge
  refine ⟨Q₀, hQ₀sub.trans hQsub, hQ₀card, fun v => ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hQ₀sub)).trans (hQdeg v)

/-! ### Patch P2: Algebraic simplicity reduction -/

section Squag

variable {n : ℕ} (S : SteinerTripleSystem n)

/-- Existence of the unique third point of a block of `S` containing distinct `u, v`. -/
lemma exists_third_point {u v : Fin n} (huv : u ≠ v) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ ∃ b ∈ S.1, u ∈ b ∧ v ∈ b ∧ w ∈ b := by
  obtain ⟨b, ⟨hb, hu, hv⟩, _⟩ := S.2.2 u v huv
  have hcard : b.card = 3 := S.2.1 b hb
  have hcard' : ((b.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((b.erase u).erase v).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  exact ⟨w, hw.2.1, hw.1, b, hb, hu, hv, hw.2.2⟩

/-- The Steiner quasigroup multiplication `u ⋆ v` associated to `S`: `u ⋆ u = u`, and for `u ≠ v`,
`u ⋆ v` is the unique third point of the block containing `{u, v}`. -/
noncomputable def squagMul (u v : Fin n) : Fin n :=
  if h : u = v then u else (exists_third_point S h).choose

lemma squagMul_self (u : Fin n) : squagMul S u u = u := by
  unfold squagMul; simp

lemma squagMul_mem_block {u v : Fin n} (huv : u ≠ v) :
    squagMul S u v ≠ u ∧ squagMul S u v ≠ v ∧
    ∃ b ∈ S.1, u ∈ b ∧ v ∈ b ∧ squagMul S u v ∈ b := by
  unfold squagMul
  simp [huv, (exists_third_point S huv).choose_spec]

lemma isThirdPoint_squagMul (u v : Fin n) : IsThirdPoint S.1 u v (squagMul S u v) := by
  by_cases huv : u = v
  · left; exact ⟨huv, by subst huv; exact squagMul_self S u⟩
  · right
    obtain ⟨hne1, hne2, hblk⟩ := squagMul_mem_block S huv
    exact ⟨huv, hne1, hne2, hblk⟩

lemma squagMul_eq_of_block {u v w : Fin n} {b : Finset (Fin n)} (hb : b ∈ S.1)
    (hu : u ∈ b) (hv : v ∈ b) (hw : w ∈ b) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    squagMul S u v = w := by
  obtain ⟨hne1, hne2, b', hb', hu', hv', hw'⟩ := squagMul_mem_block S huv
  have hbeq : b' = b := (S.2.2 u v huv).unique ⟨hb', hu', hv'⟩ ⟨hb, hu, hv⟩
  rw [hbeq] at hw'
  have hsub : ({u, v, w} : Finset (Fin n)) ⊆ b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have hbe : ({u, v, w} : Finset (Fin n)) = b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [S.2.1 b hb, hcard3])
  rw [← hbe] at hw'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
  rcases hw' with h | h | h
  · exact absurd h hne1
  · exact absurd h hne2
  · exact h

lemma squagMul_comm (u v : Fin n) : squagMul S u v = squagMul S v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · obtain ⟨hne1, hne2, b, hb, hu, hv, hw⟩ := squagMul_mem_block S huv
    exact (squagMul_eq_of_block S hb hv hu hw (Ne.symm huv) hne2.symm hne1.symm).symm

lemma squagMul_mul_left (u v : Fin n) : squagMul S u (squagMul S u v) = v := by
  by_cases huv : u = v
  · subst huv; simp [squagMul_self]
  · obtain ⟨hne1, hne2, b, hb, hu, hv, hw⟩ := squagMul_mem_block S huv
    exact squagMul_eq_of_block S hb hu hw hv hne1.symm huv hne2

lemma squagMul_mul_right (u v : Fin n) : squagMul S (squagMul S u v) v = u := by
  rw [squagMul_comm S (squagMul S u v) v, squagMul_comm S u v, squagMul_mul_left]

lemma isSubsystem_of_closed {W : Finset (Fin n)}
    (hclosed : ∀ u ∈ W, ∀ v ∈ W, squagMul S u v ∈ W) : IsSubsystem S.1 W := by
  intro u hu v hv huv
  obtain ⟨hne1, hne2, b, hb, hub, hvb, hwb⟩ := squagMul_mem_block S huv
  have hwW : squagMul S u v ∈ W := hclosed u hu v hv
  refine ⟨b, hb, hub, hvb, ?_⟩
  have hsub : ({u, v, squagMul S u v} : Finset (Fin n)) ⊆ b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u, v, squagMul S u v} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hne1.symm]),
      Finset.card_insert_of_notMem (by simp [hne2.symm]), Finset.card_singleton]
  have hbe : ({u, v, squagMul S u v} : Finset (Fin n)) = b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [S.2.1 b hb, hcard3])
  rw [← hbe]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

open Classical in
/-- **Patch P2 (Algebraic simplicity reduction):** For every `n ≥ 27`, every non-simple
Steiner triple system on `Fin n` contains a proper subsystem of order at least `9`. -/
theorem not_simple_implies_Xge9_pos (hn : 27 ≤ n) (hns : ¬IsSimple S) : 1 ≤ Xge9 S := by
  unfold IsSimple at hns
  push Not at hns
  obtain ⟨r, ⟨heqv, hcompat_rel⟩, hne_eq, hne_univ⟩ := hns
  have hcompat : ∀ u₁ u₂ v₁ v₂, r u₁ u₂ → r v₁ v₂ → r (squagMul S u₁ v₁) (squagMul S u₂ v₂) :=
    fun u₁ u₂ v₁ v₂ hu hv =>
      hcompat_rel u₁ u₂ v₁ v₂ _ _ hu hv (isThirdPoint_squagMul S u₁ v₁) (isThirdPoint_squagMul S u₂ v₂)
  let cls : Fin n → Finset (Fin n) := fun a => Finset.univ.filter (fun x => r a x)
  have hmem_cls : ∀ a x, x ∈ cls a ↔ r a x := fun a x => by simp [cls]
  have hcls_eq : ∀ a b, r a b → cls a = cls b := fun a b hab => by
    ext x; simp only [hmem_cls]
    exact ⟨fun hax => heqv.trans (heqv.symm hab) hax, fun hbx => heqv.trans hab hbx⟩
  have hcls_disj : ∀ a b, ¬r a b → Disjoint (cls a) (cls b) := fun a b hnab => by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hnab (heqv.trans ((hmem_cls a x).1 hxa) (heqv.symm ((hmem_cls b x).1 hxb)))
  -- Every congruence class is closed under squagMul
  have hcls_closed : ∀ a u v, u ∈ cls a → v ∈ cls a → squagMul S u v ∈ cls a := by
    intro a u v hu hv
    rw [hmem_cls] at hu hv ⊢
    have h1 := hcompat a u a v hu hv
    rwa [squagMul_self] at h1
  -- All congruence classes have the same cardinality
  have hcls_card_eq : ∀ a b : Fin n, (cls a).card = (cls b).card := by
    intro a b
    by_cases hab : r a b
    · rw [hcls_eq a b hab]
    · set c := squagMul S a b
      have hac : (cls a).card = (cls c).card := by
        refine Finset.card_bij (fun x _ => squagMul S x b) ?_ ?_ ?_
        · intro x hx
          rw [hmem_cls] at hx ⊢
          exact hcompat a x b b hx (heqv.refl b)
        · intro x _ y _ hxy
          have := congrArg (fun z => squagMul S z b) hxy
          simpa [squagMul_mul_right] using this
        · intro y hy
          refine ⟨squagMul S y b, ?_, squagMul_mul_right S y b⟩
          rw [hmem_cls] at hy ⊢
          have h1 := hcompat c y b b hy (heqv.refl b)
          rwa [squagMul_mul_right] at h1
      have hbc : (cls b).card = (cls c).card := by
        refine Finset.card_bij (fun x _ => squagMul S a x) ?_ ?_ ?_
        · intro x hx
          rw [hmem_cls] at hx ⊢
          exact hcompat a a b x (heqv.refl a) hx
        · intro x _ y _ hxy
          have := congrArg (fun z => squagMul S a z) hxy
          simpa [squagMul_mul_left] using this
        · intro y hy
          refine ⟨squagMul S a y, ?_, squagMul_mul_left S a y⟩
          rw [hmem_cls] at hy ⊢
          have h1 := hcompat a a c y (heqv.refl a) hy
          rwa [squagMul_mul_left] at h1
      omega
  -- Pick two inequivalent elements a, b (from hne_univ)
  obtain ⟨a, b, hnab⟩ := hne_univ
  set m := (cls a).card
  -- Pick two distinct equivalent elements u, v (from hne_eq) -> m ≥ 3
  have hm_ge3 : 3 ≤ m := by
    have hex : ∃ u v : Fin n, u ≠ v ∧ r u v := by
      rcases hne_eq with ⟨u, v, ⟨hruv, huv⟩ | ⟨hnr, rfl⟩⟩
      · exact ⟨u, v, huv, hruv⟩
      · exact absurd (heqv.refl u) hnr
    obtain ⟨u, v, huv, hruv⟩ := hex
    set w := squagMul S u v
    have hne1 : w ≠ u := (squagMul_mem_block S huv).1
    have hne2 : w ≠ v := (squagMul_mem_block S huv).2.1
    have hu : u ∈ cls u := (hmem_cls u u).2 (heqv.refl u)
    have hv : v ∈ cls u := (hmem_cls u v).2 hruv
    have hw : w ∈ cls u := hcls_closed u u v hu hv
    have hsub : ({u, v, w} : Finset (Fin n)) ⊆ cls u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, hne1.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne2.symm), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, ← hcls_card_eq a u] at hle
    exact hle
  -- Partition Finset.univ into distinct classes Q = Finset.univ.image cls
  let Q : Finset (Finset (Fin n)) := Finset.univ.image cls
  have hQ_mul : Q.card * m = n := by
    have hpart : Q.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Q, Finset.mem_image]
      exact ⟨cls x, ⟨x, trivial, rfl⟩, (hmem_cls x x).2 (heqv.refl x)⟩
    have hdisj : Set.PairwiseDisjoint (Q : Set (Finset (Fin n))) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.1 hC₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.1 hC₂ with ⟨x₂, _, rfl⟩
      apply hcls_disj x₁ x₂
      intro hr
      exact hne (hcls_eq x₁ x₂ hr)
    have hsum := Finset.card_biUnion hdisj
    rw [hpart, Finset.card_univ, Fintype.card_fin] at hsum
    have hconst : ∀ C ∈ Q, (id C).card = m := by
      intro C hC
      rcases Finset.mem_image.1 hC with ⟨x, _, rfl⟩
      exact (hcls_card_eq a x).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm
  -- Three distinct classes: cls a, cls b, cls c where c = squagMul S a b
  set c := squagMul S a b
  have hnac : ¬r a c := fun h => by
    have h1 := hcompat a a a c (heqv.refl a) h
    rw [squagMul_self, squagMul_mul_left] at h1
    exact hnab h1
  have hnbc : ¬r b c := fun h => by
    have h1 := hcompat b c b b h (heqv.refl b)
    rw [squagMul_self, squagMul_mul_right] at h1
    exact hnab (heqv.symm h1)
  have hQ_ge3 : 3 ≤ Q.card := by
    have hsub : ({cls a, cls b, cls c} : Finset (Finset (Fin n))) ⊆ Q := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem cls (Finset.mem_univ _)
    have hne_ab : cls a ≠ cls b := fun h => hnab ((hmem_cls a b).1 (h ▸ (hmem_cls b b).2 (heqv.refl b)))
    have hne_ac : cls a ≠ cls c := fun h => hnac ((hmem_cls a c).1 (h ▸ (hmem_cls c c).2 (heqv.refl c)))
    have hne_bc : cls b ≠ cls c := fun h => hnbc ((hmem_cls b c).1 (h ▸ (hmem_cls c c).2 (heqv.refl c)))
    have hcard3 : ({cls a, cls b, cls c} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card hsub
  -- Case split on Q.card = 3 vs Q.card ≥ 4
  unfold Xge9
  rw [Finset.one_le_card]
  rcases eq_or_lt_of_le hQ_ge3 with hQ3 | hQ4
  · -- Case 1: Q.card = 3 -> cls a has size m = n / 3 ≥ 9 and m < n
    refine ⟨cls a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_,
      isSubsystem_of_closed S (fun u hu v hv => hcls_closed a u v hu hv)⟩⟩
    · change 9 ≤ m; rw [← hQ3] at hQ_mul; omega
    · change m < n; rw [← hQ3] at hQ_mul; omega
  · -- Case 2: Q.card ≥ 4 -> W = cls a ∪ cls b ∪ cls c has size 3 * m ∈ [9, n - 1] and is closed!
    let W : Finset (Fin n) := cls a ∪ cls b ∪ cls c
    have hd_ab : Disjoint (cls a) (cls b) := hcls_disj a b hnab
    have hd_ac : Disjoint (cls a) (cls c) := hcls_disj a c hnac
    have hd_bc : Disjoint (cls b) (cls c) := hcls_disj b c hnbc
    have hW_card : W.card = 3 * m := by
      dsimp only [W]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd_ac, hd_bc⟩),
        Finset.card_union_of_disjoint hd_ab, ← hcls_card_eq a b, ← hcls_card_eq a c]
      ring
    have hW_closed : ∀ u ∈ W, ∀ v ∈ W, squagMul S u v ∈ W := by
      intro u hu v hv
      simp only [W, Finset.mem_union, hmem_cls] at hu hv ⊢
      rcases hu with (hua | hub) | huc <;> rcases hv with (hva | hvb) | hvc
      · left; left; have := hcompat a u a v hua hva; rwa [squagMul_self] at this
      · right; exact hcompat a u b v hua hvb
      · left; right; have := hcompat a u c v hua hvc; rwa [squagMul_mul_left] at this
      · right; rw [squagMul_comm S u v]; exact hcompat a v b u hva hub
      · left; right; have := hcompat b u b v hub hvb; rwa [squagMul_self] at this
      · left; left; have := hcompat b u c v hub hvc
        rwa [squagMul_comm S b c, squagMul_mul_right] at this
      · left; right; have := hcompat c u a v huc hva
        rwa [squagMul_comm S c a, squagMul_mul_left] at this
      · left; left; have := hcompat c u b v huc hvb; rwa [squagMul_mul_right] at this
      · right; have := hcompat c u c v huc hvc; rwa [squagMul_self] at this
    refine ⟨W, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, isSubsystem_of_closed S hW_closed⟩⟩
    · omega
    · have : 4 * m ≤ Q.card * m := Nat.mul_le_mul_right m hQ4
      omega

end Squag

end StsSubsystems.GreedyExtract

end
