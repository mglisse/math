import Voronoi.Arbitrary.Curve

/-!
# One continuing triple suffices at a multiple tie
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem image_nhds {f : ℝ → ℝ} (p : 0 < r)
    (con : ContinuousOn f (Set.Icc (-r) r)) (inj : Set.InjOn f (Set.Icc (-r) r)) :
    f '' Set.Icc (-r) r ∈ 𝓝 (f 0) := by
  have n : -r < 0 := neg_neg_of_pos p
  have m : (0:ℝ) ∈ Set.Icc (-r) r := ⟨n.le,p.le⟩
  have le := n.le.trans p.le
  have l := Set.left_mem_Icc.mpr le
  have u := Set.right_mem_Icc.mpr le
  rcases con.strictMonoOn_of_injOn_Icc' le inj with h|h
  · exact mem_of_superset (Icc_mem_nhds (h l m n) (h m u p)) (intermediate_value_Icc le con)
  · exact mem_of_superset (Icc_mem_nhds (h m u p) (h l m n)) (intermediate_value_Icc' le con)

/-- Relative openness in the second curve follows by applying its
coordinate to a small arc of the first curve. -/
theorem Curve.include_arc (c : Curve L U x) (q : Curve L V x) {P : R3 → Prop}
    (h : ∀ᶠ y in 𝓝 x, y ∈ ties L U → y ∈ ties L V ∧ P y) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L V → P y := by
  let f (t : ℝ) := q.z (c.Y L t)
  have e : ∀ᶠ t in 𝓝 (0:ℝ), P (q.Y L (f t)) ∧ c.z (q.Y L (f t)) = t ∧
      ContinuousAt f t := by
    filter_upwards [c.local_data,c.tend.eventually h,c.tend.eventually q.left] with t m a b
    have d := a m.1
    unfold f
    rw [b d.1]
    exact ⟨d.2,m.2.1,q.cont.continuousAt.comp m.2.2⟩
  obtain ⟨r,p,g⟩ := interval_near e
  have inj : Set.InjOn f (Set.Icc (-r) r) := by
    intro a ha b hb eq
    exact (g _ ha).2.1.symm.trans ((congrArg (fun u => c.z (q.Y L u)) eq).trans (g _ hb).2.1)
  have m := image_nhds p (fun t ht => (g _ ht).2.2.continuousWithinAt) inj
  have z : f 0 = 0 := by unfold f; rw [c.start,q.zero]
  rw [z] at m
  apply q.cover
  filter_upwards [m] with t ht
  obtain ⟨a,ha,rfl⟩ := ht
  exact (g _ ha).1

def Continues (L : α → Site R3) (T : Finset α) (x : R3) :=
  ∃ U ⊆ T, Triple L U x ∧ ∀ᶠ y in 𝓝 x, y ∈ ties L U → y ∈ ties L T

theorem Continues.all [Fintype α] (c : Continues L T x) (sub : V ⊆ T) (g : Triple L V x) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L V → y ∈ ties L T := by
  obtain ⟨U,_,h,w⟩ := c
  obtain ⟨a⟩ := h.curve
  obtain ⟨b⟩ := g.curve
  exact a.include_arc b (w.mono fun _ k m => ⟨sub_ties (k m) sub,k m⟩)

theorem Continues.win [Fintype α] (c : Continues L T x) (w : Exact L T x)
    (sub : V ⊆ T) (g : Triple L V x) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L V → Exact L T y := by
  have b : V.Nonempty := Finset.card_pos.mp (by rw [g.card]; decide)
  filter_upwards [c.all sub g,outside_near w] with y h o e
  exact Exact.of_ties (b.mono sub) (h e) o

end Voronoi.Arbitrary
