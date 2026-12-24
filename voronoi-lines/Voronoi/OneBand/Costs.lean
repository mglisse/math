import Voronoi.OneBand.Radius

/-!
# Using an iterated logarithm throughout the geometric counts

At depth one this is equivalent to the earlier polynomial estimate.
-/

namespace Voronoi

variable {f : ℕ → ℕ}

instance (r : ℕ) : Short.Costs (Agreement.Bound r) where
  constant := Agreement.Bound.const
  add := Agreement.Bound.add
  mul := Agreement.Bound.mul
  repetition := Recursive.price r

theorem Agreement.Bound.small (a : Agreement.Bound 1 f) : Repetition.Small f := by
  obtain ⟨k,c⟩ := a.power_bound
  exact (((Repetition.Small.log.add (.const 1)).add (.const 2)).pow k).mono c

theorem Repetition.Small.iterated (a : Repetition.Small f) : Agreement.Bound 1 f := by
  obtain ⟨k,c⟩ := a.bound
  refine (((Agreement.Bound.step 1).add (.const 1)).pow k).mono ?_
  intro h
  exact c h

theorem Short.Slow.iterated (a : Short.Slow f) : Agreement.Bound 1 f :=
  (Repetition.Small.costs a).iterated

end Voronoi
