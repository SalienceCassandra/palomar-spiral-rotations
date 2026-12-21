module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

/-!
# How many probes distinguish all rotations of a 360-position pattern?

A probe at index i reads one bit at i + h for an unknown shift h. One fixed
choice of indices must work for every h. A set of 42 probes suffices. The
lower bound rules out every possible choice of 41 or fewer. This question
concerns identifying an unknown shift, even when no candidate is given.
The bounds concern the discrete pattern and noiseless readings.
-/

@[expose] public section

namespace ElasticSpiral.Charts

/-- A light at position h is on if at least one of 36, 24, 20 and 45 divides h.
Each divisor divides 360, so the same rule applies across the end of the cycle. -/
def mask (h : ℕ) : Bool := h%36 == 0 || h%24 == 0 || h%20 == 0 || h%45 == 0

end ElasticSpiral.Charts

namespace ElasticSpiral.Uniform

/-- The same finite set S of probe indices is used for every unknown shift.
If shifts a and b in 0 through 359 yield equal bits at every probe, they must coincide.
Indices in S can be any natural numbers, even larger than one period. -/
def separates (S : Finset ℕ) : Prop :=
  ∀ a b : ℕ, a < 360 → b < 360 → (∀ i ∈ S, ElasticSpiral.Charts.mask (i+a) =
    ElasticSpiral.Charts.mask (i+b)) → a = b

/-- Among all fixed probe sets distinguishing the 360 shifts, some set has size
42 and every such set has size at least 42. -/
theorem minimum : IsLeast {n : ℕ | ∃ S : Finset ℕ, separates S ∧ S.card = n} 42 := by
  sorry

end ElasticSpiral.Uniform
