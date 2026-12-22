import Voronoi.Cubics.Words

/-!
# Height as local coordinate on a three-line equality curve
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

/-- Signed area of the triangle of feet projected to the horizontal plane,
with the factor 1/2 omitted. -/
def area (o : Order3 S) (L : β → Site R3) (p : R3) : ℝ :=
  let v := (L o.j).foot p - (L o.i).foot p
  let w := (L o.k).foot p - (L o.i).foot p
  v 0 * w 1 - v 1 * w 0

theorem area_joint (o : Order3 S) :
    Continuous (fun u : (β → Site R3) × R3 => area o u.1 u.2) := by
  unfold area Site.foot Site.atStation Site.station
  fun_prop

theorem horizontal {v w h : R3} (e : v 0*w 1 - v 1*w 0 ≠ 0)
    (a : ⟪v,h⟫ = 0) (b : ⟪w,h⟫ = 0) (c : ⟪pt 0 0 1,h⟫ = 0) : h = 0 := by
  simp only [inner_pt,pt_x,pt_y,pt_z,zero_mul,zero_add,one_mul] at a b c
  rw [c,mul_zero,add_zero] at a b
  have x : h 0 = 0 := by
    apply (mul_eq_zero.mp (show (v 0*w 1-v 1*w 0)*h 0 = 0 from ?_)).resolve_left e
    linear_combination w 1 * a - v 1 * b
  have y : h 1 = 0 := by
    apply (mul_eq_zero.mp (show (v 0*w 1-v 1*w 0)*h 1 = 0 from ?_)).resolve_left e
    linear_combination v 0 * b - w 0 * a
  ext j
  fin_cases j <;> assumption

variable [Fintype β]

theorem chart {o : Order3 S} (w : Triple L S p) (e : area o L p ≠ 0) :
    ∃ c : Order3.Chart L o p, c.v = pt 0 0 1 :=
  o.chart_with w (fun _ => horizontal e)

theorem higher {o : Order3 S} (w : Triple L S p) (e : area o L p ≠ 0)
    (h : Exact L S p) {U : Set R3} (inside : U ∈ 𝓝 p) :
    ∃ q ∈ U, Exact L S q ∧ p 2 < q 2 := by
  obtain ⟨c,d⟩ := chart w e
  have a := (c.curve.local_data.and (c.curve.tend.eventually (outside_near h))).and
    (c.curve.tend.eventually (eventually_mem_set.mpr inside))
  obtain ⟨t,⟨⟨⟨tie,z,_⟩,out⟩,mem⟩,pos⟩ :=
    ((a.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  refine ⟨_,mem,Exact.of_ties ⟨o.i,o.left⟩ tie out,?_⟩
  have g : ⟪c.v,c.curve.Y L t - p⟫ = t := z
  simp [d,inner_pt] at g
  exact sub_pos.mp (g.symm ▸ (show 0 < t from pos))

/-- The tie at a sample can be preserved at its exact height. -/
theorem stay {o : Order3 S} (w : Triple L S p) (e : area o L p ≠ 0)
    (h : Exact L S p) {U : Set R3} (inside : U ∈ 𝓝 p) :
    ∀ᶠ B in 𝓝 L, ∃ q ∈ U, Exact B S q ∧ q 2 = p 2 := by
  obtain ⟨c,d⟩ := chart w e
  have a : ∀ᶠ z : (β → Site R3) × R3 in 𝓝 (L,p), z.2 ∈ U :=
    continuousAt_snd inside
  obtain ⟨r,pos,b⟩ := c.curve.near (P:=fun B y => Outside B S y ∧ y ∈ U)
    ((outside_joint h).and a)
  have f : Continuous (fun B : β → Site R3 => (B,(0:ℝ))) := by fun_prop
  filter_upwards [b,(f.continuousAt (x:=L)).eventually c.curve.right] with B u v
  obtain ⟨tie,⟨out,mem⟩,_⟩ := u 0 ⟨(neg_neg_of_pos pos).le,pos.le⟩
  refine ⟨_,mem,Exact.of_ties ⟨o.i,o.left⟩ tie out,?_⟩
  have g : ⟪c.v,c.curve.Y B 0 - p⟫ = 0 := v.2.1
  simpa [d,inner_pt,sub_eq_zero] using g

end
end Voronoi.Switches
