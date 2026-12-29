module

public import StsSubsystemsSolution
public import StsSubsystems

/-!
# Axiom Audit for `StsSubsystemsSolution` and `StsSubsystems`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Verifies via `#guard_msgs` and `#print axioms` that all seven flagship Palomar theorems and the
key supporting theorems depend strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'PalomarStsSubsystems.universal_entropy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.universal_entropy_bound

/-- info: 'PalomarStsSubsystems.greedy_subpacking_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.greedy_subpacking_extraction

/-- info: 'PalomarStsSubsystems.order_ge_9_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.order_ge_9_rate

/-- info: 'PalomarStsSubsystems.heinlein_ostergard_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.heinlein_ostergard_poisson

/-- info: 'PalomarStsSubsystems.quackenbush_exact_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.quackenbush_exact_limit

/-- info: 'PalomarStsSubsystems.planar_sts_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.planar_sts_asymptotic

/-- info: 'PalomarStsSubsystems.simple_sts_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PalomarStsSubsystems.simple_sts_asymptotic

/-- info: 'StsSubsystems.OrderNine.stsCount_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.OrderNine.stsCount_nine

/-- info: 'StsSubsystems.GreedyExtract.not_simple_implies_Xge9_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.GreedyExtract.not_simple_implies_Xge9_pos

/-- info: 'StsSubsystems.BregmanMatching.bregman_minc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.BregmanMatching.bregman_minc

/-- info: 'StsSubsystems.BregmanMatching.log_pm_le_sum_discreteA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.BregmanMatching.log_pm_le_sum_discreteA

/-- info: 'StsSubsystems.DiscreteConcavity.discreteJ_le_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.DiscreteConcavity.discreteJ_le_closed

/-- info: 'StsSubsystems.Regimes.regime_I_order9_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.Regimes.regime_I_order9_mean

/-- info: 'StsSubsystems.Regimes.regime_I_order9_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.Regimes.regime_I_order9_second_moment

/-- info: 'StsSubsystems.Regimes.regime_I_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.Regimes.regime_I_tail

/-- info: 'StsSubsystems.Regimes.regime_II_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.Regimes.regime_II_tail

/-- info: 'StsSubsystems.Regimes.regime_III_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StsSubsystems.Regimes.regime_III_tail
