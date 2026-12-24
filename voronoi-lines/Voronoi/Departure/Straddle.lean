import Voronoi.Departure.Net
import Voronoi.Arbitrary.Chord
import Voronoi.Perturb.Density

/-!
# A strict pair survives small perturbations, including at a shared foot
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

open Filter
open scoped Topology

theorem better (distinct : Arbitrary.Distinct L) (ne : i ≠ j)
    (tie : (L i).score X = (L j).score X) {W : Set R3} (near : W ∈ 𝓝 X) :
    ∃ Y ∈ W, (L j).score Y < (L i).score Y := by
  have move (v : R3) : ∀ᶠ t : ℝ in 𝓝[>] 0, X+t • v ∈ W := by
    have e : Continuous (fun t : ℝ => X+t • v) := by fun_prop
    exact (e.continuousAt (x:=0)).continuousWithinAt.preimage_mem_nhdsWithin (by simpa using near)
  by_cases a : (L i).foot X = (L j).foot X
  · obtain ⟨t,m,p⟩ := ((move (L i).u).and self_mem_nhdsWithin).exists
    have pos : 0 < t := p
    refine ⟨_,m,?_⟩
    rw [← sub_pos,Arbitrary.slope_eq tie]
    apply mul_pos pos
    rw [Arbitrary.slope,a,sub_self,inner_zero_left,zero_add,Site.direction_sq,one_pow]
    exact div_pos (mul_pos pos (Arbitrary.angle_gap (distinct j i ne.symm X a.symm))) (by norm_num)
  let v := (L i).foot X - (L j).foot X
  have d : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_sub_pos_iff.mpr a)
  have c : Continuous (fun t => Arbitrary.slope L X i j t v) := by unfold Arbitrary.slope; fun_prop
  have w : 0 < Arbitrary.slope L X i j 0 v := by simpa [Arbitrary.slope,v] using d
  have l := (c.continuousAt (x:=0)).eventually_const_lt w
  obtain ⟨t,⟨mt,p⟩,h⟩ := (((move v).and self_mem_nhdsWithin).and
    (l.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,mt,?_⟩
  rw [← sub_pos,Arbitrary.slope_eq tie]
  exact mul_pos (show 0 < t from p) h

/-- At the perturbed tie one can retain any open conditions on the
lines and query point. -/
theorem straddle (distinct : Arbitrary.Distinct L) (ne : i ≠ j)
    (tie : (L i).score X = (L j).score X) {P : (ι → Site R3) → R3 → Prop}
    (keep : ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), P z.1 z.2) :
    ∀ᶠ S in 𝓝 L, ∃ Y, P S Y ∧ (S i).score Y = (S j).score Y := by
  obtain ⟨U,u,W,w,s⟩ := mem_nhds_prod_iff.mp keep
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨A,a,l⟩ := better distinct ne tie (Metric.ball_mem_nhds X p)
  obtain ⟨B,b,m⟩ := better distinct ne.symm tie.symm (Metric.ball_mem_nhds X p)
  have stable (x : R3) (i : ι) : Continuous (fun S : ι → Site R3 => (S i).score x) := by
    unfold Site.score Site.station
    fun_prop
  filter_upwards [u,((stable A j).continuousAt (x:=L)).eventually_lt (stable A i).continuousAt l,
    ((stable B i).continuousAt (x:=L)).eventually_lt (stable B j).continuousAt m] with S d left right
  have con (i) : Continuous (S i).score := by unfold Site.score Site.station; fun_prop
  obtain ⟨Y,y,e⟩ := (convex_ball X r).isPreconnected.intermediate_value₂ b a
    (con i).continuousOn (con j).continuousOn right.le left.le
  exact ⟨Y,s (show (S,Y) ∈ U ×ˢ W from ⟨d,h y⟩),e⟩

end
end Voronoi.Departure
