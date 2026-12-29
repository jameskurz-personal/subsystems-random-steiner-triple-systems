module

public import StsSubsystems.PalomarDefs
public import StsSubsystems.MainTheorem

/-!
# Palomar Solution: *Subsystems of Random Steiner Triple Systems*

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Discharges all seven flagship theorems from `StsSubsystemsChallenge.lean` unconditionally without
importing `StsSubsystemsChallenge.lean`, with zero `sorry`, zero `native_decide`, and dependence strictly
on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarStsSubsystems

open Filter Topology
open scoped Classical

/-- **Theorem 2 (Universal Non-Asymptotic Concave Entropy Bound).** -/
theorem universal_entropy_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hne : 1 ≤ tdCount G) :
    Real.log (tdCount G : ℝ) ≤ ∑ e ∈ G.edgeFinset, discreteJ n (edgeCodegree G e) :=
  StsSubsystems.MainTheorem.universal_entropy_bound G hne

/-- **Lemma 3 (Deterministic Greedy Sub-Packing Extraction).** -/
theorem greedy_subpacking_extraction {w : ℕ} (hw : 7 ≤ w) (S : SteinerTripleSystem w)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ w - 1) :
    ∃ Q : Finset (Finset (Fin w)), Q ⊆ S.1 ∧ Q.card = w * r / 12 ∧ ∀ v, repCount Q v ≤ r :=
  StsSubsystems.MainTheorem.greedy_subpacking_extraction hw S r hr1 hr2

/-- **Theorem 1(1) (Exact `O(n^{-3})` Rate for Subsystems of Order `≥ 9`).** -/
theorem order_ge_9_rate :
    Tendsto (fun n : ℕ => uExp (fun S : SteinerTripleSystem n => (Xge9 S : ℝ)) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) ∧
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => 1 ≤ Xge9 S) * (n : ℝ) ^ 3)
      orders (𝓝 (1 / 432)) :=
  StsSubsystems.MainTheorem.order_ge_9_rate

/-- **Theorem 1(2) (Heinlein–Östergård Conjecture 1 — Full Poisson Limit Law).** -/
theorem heinlein_ostergard_poisson (k : ℕ) :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => Xge7 S = k))
      orders (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ) ^ k / k.factorial)) :=
  StsSubsystems.MainTheorem.heinlein_ostergard_poisson k

/-- **Theorem 1(3) (Exact Quackenbush Limit).** -/
theorem quackenbush_exact_limit :
    Tendsto (fun n : ℕ => uProb (fun S : SteinerTripleSystem n => IsPlanar S))
      orders (𝓝 (Real.exp (-1 / 168))) :=
  StsSubsystems.MainTheorem.quackenbush_exact_limit

/-- **Theorem 1(4) (Exact Asymptotic Count of Planar / Subsystem-Free STSs).** -/
theorem planar_sts_asymptotic :
    Tendsto (fun n : ℕ => (planarStsCount n : ℝ) / planarStsFormula n) orders (𝓝 1) :=
  StsSubsystems.MainTheorem.planar_sts_asymptotic

/-- **Theorem 1(5) (Almost All STSs Are Algebraically Simple).** -/
theorem simple_sts_asymptotic :
    (∃ C : ℝ, ∀ᶠ n in orders, uProb (fun S : SteinerTripleSystem n => ¬IsSimple S) ≤ C / (n : ℝ) ^ 3) ∧
    Tendsto (fun n : ℕ => (simpleStsCount n : ℝ) / simpleStsFormula n) orders (𝓝 1) :=
  StsSubsystems.MainTheorem.simple_sts_asymptotic

end PalomarStsSubsystems

end
