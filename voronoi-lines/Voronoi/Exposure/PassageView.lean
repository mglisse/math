import Voronoi.Exposure.PassageReserve

/-!
# Avoiding horizontal lines and coincidences at the gap heights
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def Active (S : Sample R3 (some d)) (U : R3) := ∀ i, inner ℝ (S.L i).u U ≠ 0

theorem all_active (S : Sample R3 (some d)) (U : R3) (unit : ‖U‖ = 1) :
    ∃ V, ‖V‖ = 1 ∧ ‖U-V‖ < 1/20 ∧ Active S V := by
  let T := Finset.univ.image fun i => (S.L i).u
  obtain ⟨W,_,avoid⟩ := Log.Wall.avoid Frame.euclidean T (by
    rintro _ m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact norm_ne_zero_iff.mp ((S.L i).unit.trans_ne one_ne_zero))
  let Z (t : ℝ) := U+t • W
  have eq : Z 0 = U := by simp [Z]
  have c : Continuous Z := by unfold Z; fun_prop
  have p : 0 < ‖Z 0‖ := by rw [eq,unit]; exact zero_lt_one
  have v : ContinuousAt (fun t => ‖U-Frame.direction (Z t)‖) 0 :=
    (continuousAt_const.sub (((c.norm.continuousAt).inv₀ p.ne').smul c.continuousAt)).norm
  have z : ‖U-Frame.direction (Z 0)‖ < 1/20 := by
    rw [eq,Frame.direction,unit,inv_one,one_smul,sub_self,norm_zero]
    norm_num
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), Active S (Z t) := by
    refine eventually_all.mpr fun i => ?_
    have f : Continuous (fun t => inner ℝ (S.L i).u (Z t)) := by fun_prop
    by_cases h : inner ℝ (S.L i).u U = 0
    · have a := avoid _ (mem_image_of_mem _ (mem_univ i))
      filter_upwards [self_mem_nhdsWithin] with t b
      unfold Z
      rw [inner_add_right,h,zero_add,real_inner_smul_right,real_inner_comm]
      exact mul_ne_zero (show 0 < t from b).ne' a
    · exact ((f.continuousAt (x:=0)).eventually (isOpen_ne.eventually_mem
        (by simpa only [Set.mem_setOf,eq] using h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,a,k,l⟩ := (g.and (((c.norm.continuousAt.eventually_const_lt p).and
    (v.eventually_lt_const z)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,Frame.dir_unit k,l,?_⟩
  intro i
  rw [Frame.direction,real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero k.ne') (a i)

theorem unique (active : Active S U) (ne : i ≠ j)
    (a : place (S.L i) U p = place (S.L j) U p)
    (b : place (S.L i) U z = place (S.L j) U z) : p = z := by
  have h : Arbitrary.Distinct S.L := S.sites
  have foot (i : S.label) (p : ℝ) : (S.L i).foot (place (S.L i) U p) = place (S.L i) U p :=
    Arbitrary.foot_at _ _
  have c := h.contact ne (x:=place (S.L i) U p) (y:=place (S.L i) U z)
    (by rw [foot,a,foot]) (by rw [foot,b,foot])
  rw [foot,foot] at c
  exact (position (active i) p).symm.trans ((congrArg (fun x => inner ℝ x U) c).trans
    (position (active i) z))

theorem gap (active : Active S U) (p : 0 < z) :
    ∃ H, H ∈ Ioo (2*z) (3*z) ∧ ∀ i j, i ≠ j → place (S.L i) U H ≠ place (S.L j) U H := by
  have a : ∀ᶠ H in 𝓝[>] (2*z), ∀ i j, i ≠ j →
      place (S.L i) U H ≠ place (S.L j) U H := by
    simp only [eventually_all]
    intro i j ne
    by_cases w : place (S.L i) U (2*z) = place (S.L j) U (2*z)
    · filter_upwards [self_mem_nhdsWithin] with t h e
      exact (show 2*z < t from h).ne (unique active ne w e)
    · have c (i) : Continuous (place (S.L i) U) := by
        unfold place Site.atStation
        fun_prop
      exact (((c i).continuousAt.sub (c j).continuousAt).eventually_ne (sub_ne_zero.mpr w) |>.mono
        fun _ h => sub_ne_zero.mp h).filter_mono nhdsWithin_le_nhds
  exact (Eventually.and (Ioo_mem_nhdsGT (by linarith : 2*z < 3*z)) a).exists

end Flow

end
end Voronoi.Exposure
