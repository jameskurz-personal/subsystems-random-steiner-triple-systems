module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Palomar Challenge Specification: *Subsystems of Random Steiner Triple Systems*

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

This file is standalone over Mathlib only. It defines all objects from scratch and states the
seven flagship theorems of *Subsystems of Random Steiner Triple Systems: Proof of the
Heinlein–Östergård Conjecture and the Exact Quackenbush Limit* with intentional `sorry` stubs.
`StsSubsystemsSolution.lean` and `StsSubsystems` do not import this file;
`scripts/KernelComparator.lean` checks in the Lean 4 kernel that every definition and theorem
statement in `StsSubsystemsSolution` is definitionally identical to this specification.
-/

@[expose] public section

namespace PalomarStsSubsystems

open Filter Topology

/-! ### Steiner triple systems and triangle decompositions -/

section Blocks

variable {α : Type*}

/-- A Steiner triple system on `α`: a set of `3`-element blocks such that every pair of distinct
points lies in exactly one block. -/
def IsSTS (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧ ∀ u v : α, u ≠ v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

/-- A triangle decomposition of a simple graph `G`: a set of `3`-element blocks whose edges
partition the edges of `G`. -/
def IsTriangleDecomp (G : SimpleGraph α) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
  (∀ b ∈ B, ∀ u ∈ b, ∀ v ∈ b, u ≠ v → G.Adj u v) ∧
  ∀ u v : α, G.Adj u v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

end Blocks

/-- The Steiner triple systems on `Fin n`. -/
abbrev SteinerTripleSystem (n : ℕ) := {B : Finset (Finset (Fin n)) // IsSTS B}

noncomputable instance (n : ℕ) : Fintype (SteinerTripleSystem n) := Fintype.ofFinite _

/-- The number `S_n` of labelled Steiner triple systems on `n` points. -/
noncomputable def stsCount (n : ℕ) : ℕ := Fintype.card (SteinerTripleSystem n)

/-- The triangle decompositions of a simple graph `G` on `Fin n`. -/
abbrev TriangleDecomp {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {B : Finset (Finset (Fin n)) // IsTriangleDecomp G B}

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (TriangleDecomp G) :=
  Fintype.ofFinite _

/-- The number `TD(G)` of triangle decompositions of `G`. -/
noncomputable def tdCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Fintype.card (TriangleDecomp G)

/-- Admissible orders `n ≡ 1, 3 (mod 6)`. -/
def Admissible (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 3

/-- The filter `n → ∞` along admissible orders `n ≡ 1, 3 (mod 6)`. -/
def orders : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | Admissible n}

/-! ### Uniform probability and expectation on `SteinerTripleSystem n` -/

/-- The probability of an event `P` under a uniformly random labelled `STS(n)`. -/
noncomputable def uProb {n : ℕ} (P : SteinerTripleSystem n → Prop) : ℝ :=
  (Nat.card {S : SteinerTripleSystem n // P S} : ℝ) / stsCount n

/-- The expectation of a real-valued function `f` under a uniformly random labelled `STS(n)`. -/
noncomputable def uExp {n : ℕ} (f : SteinerTripleSystem n → ℝ) : ℝ :=
  (∑ S : SteinerTripleSystem n, f S) / stsCount n

/-! ### Subsystems, planarity, and algebraic simplicity -/

section Subsystems

variable {n : ℕ}

/-- A subset `W ⊆ Fin n` is a subsystem of a Steiner triple system `B` if for every pair of
distinct points `u, v ∈ W`, the unique block of `B` containing `{u, v}` is contained in `W`. -/
def IsSubsystem (B : Finset (Finset (Fin n))) (W : Finset (Fin n)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ b ∈ B, u ∈ b ∧ v ∈ b ∧ b ⊆ W

open Classical in
/-- The finset of order-`w` subsystems of `S`. -/
noncomputable def subsystemsOfOrder (S : SteinerTripleSystem n) (w : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard w).filter (IsSubsystem S.1)

open Classical in
/-- The number `X_w(S)` of order-`w` subsystems of `S`. -/
noncomputable def subsystemCount (S : SteinerTripleSystem n) (w : ℕ) : ℕ :=
  (subsystemsOfOrder S w).card

open Classical in
/-- The number `X_{≥ 7}(S)` of proper nontrivial subsystems (`7 ≤ |W| < n`) of `S`. -/
noncomputable def Xge7 (S : SteinerTripleSystem n) : ℕ :=
  (Finset.univ.filter fun W : Finset (Fin n) => 7 ≤ W.card ∧ W.card < n ∧ IsSubsystem S.1 W).card

open Classical in
/-- The number `X_{≥ 9}(S)` of proper subsystems of order at least `9` (`9 ≤ |W| < n`) of `S`. -/
noncomputable def Xge9 (S : SteinerTripleSystem n) : ℕ :=
  (Finset.univ.filter fun W : Finset (Fin n) => 9 ≤ W.card ∧ W.card < n ∧ IsSubsystem S.1 W).card

/-- A Steiner triple system is *planar* (or *subsystem-free*) if it has no proper nontrivial
subsystem. -/
def IsPlanar (S : SteinerTripleSystem n) : Prop := Xge7 S = 0

/-- The number of labelled planar (subsystem-free) Steiner triple systems on `Fin n`. -/
noncomputable def planarStsCount (n : ℕ) : ℕ :=
  Nat.card {S : SteinerTripleSystem n // IsPlanar S}

/-- The third-point relation of a Steiner triple system: `w = u ⋆ v` means `w = u` when `u = v`,
and otherwise `{u, v, w}` is the unique block containing `{u, v}`. -/
def IsThirdPoint (B : Finset (Finset (Fin n))) (u v w : Fin n) : Prop :=
  (u = v ∧ w = u) ∨ (u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ ∃ b ∈ B, u ∈ b ∧ v ∈ b ∧ w ∈ b)

/-- A congruence on the Steiner quasigroup `(Fin n, ⋆)` associated to `S`. -/
def IsCongruence (S : SteinerTripleSystem n) (r : Fin n → Fin n → Prop) : Prop :=
  Equivalence r ∧
    ∀ u₁ u₂ v₁ v₂ w₁ w₂, r u₁ u₂ → r v₁ v₂ →
      IsThirdPoint S.1 u₁ v₁ w₁ → IsThirdPoint S.1 u₂ v₂ w₂ → r w₁ w₂

/-- A Steiner triple system is *algebraically simple* if its Steiner quasigroup admits only the
equality and universal congruences. -/
def IsSimple (S : SteinerTripleSystem n) : Prop :=
  ∀ r : Fin n → Fin n → Prop, IsCongruence S r →
    (∀ u v, r u v ↔ u = v) ∨ (∀ u v, r u v)

/-- The number of labelled algebraically simple Steiner triple systems on `Fin n`. -/
noncomputable def simpleStsCount (n : ℕ) : ℕ :=
  Nat.card {S : SteinerTripleSystem n // IsSimple S}

/-- The repetition count `r_v(Q)`: number of blocks of `Q` containing `v`. -/
def repCount (Q : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (Q.filter fun b => v ∈ b).card

end Subsystems

/-! ### Asymptotic formulas and universal entropy kernel -/

/-- The asymptotic count of planar (subsystem-free) Steiner triple systems:
`√(3/2) e^{65/252} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
noncomputable def planarStsFormula (n : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (65 / 252) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) *
      Real.exp ((1 / 12 + Real.log 2 / 2) * n)

/-- The asymptotic count of algebraically simple Steiner triple systems (same leading constant
`e^{19/72}` as all Steiner triple systems):
`√(3/2) e^{19/72} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
noncomputable def simpleStsFormula (n : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (19 / 72) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) *
      Real.exp ((1 / 12 + Real.log 2 / 2) * n)

open Classical in
/-- The codegree `c_G(u, v) = |N_G(u) ∩ N_G(v)|` of two vertices in `G`. -/
noncomputable def codegree {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card

open Classical in
/-- The codegree `c_G(e)` of an undirected edge `e ∈ Sym2 (Fin n)`. -/
noncomputable def edgeCodegree {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℕ :=
  (Finset.univ.filter fun w : Fin n => ∀ u ∈ e, G.Adj u w).card

/-- The discrete Brégman–Minc entropy sequence `a_d = log(d!) / (2 d)` for `d ≥ 1` (and `0` at `0`). -/
noncomputable def discreteA (d : ℕ) : ℝ :=
  if d = 0 then 0 else Real.log (d.factorial : ℝ) / (2 * (d : ℝ))

/-- The piecewise-linear concave interpolation of `discreteA` on `[1, ∞)`. -/
noncomputable def piecewiseA (t : ℝ) : ℝ :=
  let d := max 1 ⌊t⌋₊
  discreteA d + (discreteA (d + 1) - discreteA d) * (t - (d : ℝ))

/-- The finite-permutation exposure weight `k (k - 1) / (n (n - 1) (n - 2))`. -/
noncomputable def permWeight (n k : ℕ) : ℝ :=
  ((k * (k - 1) : ℕ) : ℝ) / ((n * (n - 1) * (n - 2) : ℕ) : ℝ)

/-- The finite-permutation 9-pair disjointness probability
`(k - 2)(k - 3)(k - 4) / ((n - 3)(n - 4)(n - 5))`. -/
noncomputable def permProb3 (n k : ℕ) : ℝ :=
  (((k - 2) * (k - 3) * (k - 4) : ℕ) : ℝ) / (((n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ)

/-- The discrete universal entropy kernel `J_disc(n, c)` per edge of codegree `c`. -/
noncomputable def discreteJ (n c : ℕ) : ℝ :=
  if c ≤ 1 then 0
  else ∑ k ∈ Finset.range n, permWeight n k * (2 * piecewiseA (1 + ((c - 1 : ℕ) : ℝ) * permProb3 n k))

/-! ### Challenge theorem stubs -/

section Statements

open scoped Classical

/-- **Theorem 2 (Universal Non-Asymptotic Concave Entropy Bound):**
For every finite simple graph `G` on `Fin n` with at least one triangle decomposition,
`log TD(G) ≤ ∑_{e ∈ E(G)} J_disc(n, c_G(e))`. -/
theorem universal_entropy_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hne : 1 ≤ tdCount G) :
    Real.log (tdCount G : ℝ) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) := by
  sorry

/-- **Lemma 3 (Deterministic Greedy Sub-Packing Extraction):**
Every `STS(w)` (`w ≥ 7`) contains a partial subsystem `Q` of size `⌊w r / 12⌋` with maximum
vertex repetition count at most `r`, for any `1 ≤ r ≤ (w - 1) / 2`. -/
theorem greedy_subpacking_extraction {w : ℕ} (hw : 7 ≤ w) (S : SteinerTripleSystem w)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ w - 1) :
    ∃ Q : Finset (Finset (Fin w)), Q ⊆ S.1 ∧ Q.card = w * r / 12 ∧ ∀ v, repCount Q v ≤ r := by
  sorry

/-- **Theorem 1(1) (Exact `O(n^{-3})` Rate for Subsystems of Order `≥ 9`):**
`E[X_{≥ 9}] * n^3 → 1 / 432` and `ℙ(X_{≥ 9} ≥ 1) * n^3 → 1 / 432`. -/
theorem order_ge_9_rate :
    Tendsto (fun n : ℕ => uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) ∧
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) := by
  sorry

/-- **Theorem 1(2) (Heinlein–Östergård Conjecture 1 — Full Poisson Limit Law):**
For every `k : ℕ`, `ℙ(X_{≥ 7}(𝐒) = k) → e^{-1/168} (1/168)^k / k!`. -/
theorem heinlein_ostergard_poisson (k : ℕ) :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => Xge7 S = k))
      orders (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ) ^ k / k.factorial)) := by
  sorry

/-- **Theorem 1(3) (Exact Quackenbush Limit):**
`ℙ(𝐒 is planar) = ℙ(X_{≥ 7}(𝐒) = 0) → e^{-1/168}`. -/
theorem quackenbush_exact_limit :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => IsPlanar S))
      orders (𝓝 (Real.exp (-1 / 168))) := by
  sorry

/-- **Theorem 1(4) (Exact Asymptotic Count of Planar / Subsystem-Free STSs):**
`|STS_planar(n)| / planarStsFormula n → 1`. -/
theorem planar_sts_asymptotic :
    Tendsto (fun n : ℕ => (planarStsCount n : ℝ) / planarStsFormula n) orders (𝓝 1) := by
  sorry

/-- **Theorem 1(5) (Almost All STSs Are Algebraically Simple):**
`ℙ(𝐒 is not simple) = O(n^{-3})` and `|STS_simple(n)| / simpleStsFormula n → 1`. -/
theorem simple_sts_asymptotic :
    (∃ C : ℝ, ∀ᶠ n in orders, uProb (fun S : SteinerTripleSystem n => ¬IsSimple S) ≤ C / (n : ℝ) ^ 3) ∧
    Tendsto (fun n : ℕ => (simpleStsCount n : ℝ) / simpleStsFormula n) orders (𝓝 1) := by
  sorry

end Statements

end PalomarStsSubsystems

end
