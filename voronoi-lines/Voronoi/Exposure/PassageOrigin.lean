import Voronoi.Exposure.PassageCount

/-!
# Moving the projection center within the separating plane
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

open Log

variable {f : Frame R3} {O P Q : R3}

def Across (S : Sample R3 (some d)) (M : Wall R3) (s : S.label → Bool)
    (i j : S.label) (W : Finset S.label) (l u : ℝ) :=
  Pass S s i j W l u ∧ M.Splits (S.Q W i) (S.Q W j)

theorem upper (w : S.Hit W i j) (c : S.label) (T : Finset S.label)
    (a : ‖S.Q T c‖^2 < z) :
    2*inner ℝ (S.X W) (S.Q T c)-2*(S.L i).score (S.X W) < z := by
  have b := (S.L c).power_at (S.X W) ((S.L c).station (S.X T))
  rw [← Site.foot] at b
  unfold Sample.Q at *
  linarith only [a,b,(S.s.mark _ w.mem).wins.win w.left c,
    sq_nonneg ((S.L c).station (S.X T)-(S.L c).station (S.X W))]

theorem between {t : ℝ} (m : t ∈ Icc (0:ℝ) 1) (r : ℝ)
    (a : 2*inner ℝ X P-r < z) (b : 2*inner ℝ X Q-r < z) :
    2*inner ℝ X (Gate.point P Q t)-r < z := by
  rw [Gate.point,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases m.1.eq_or_lt with e|e
  · rw [← e,sub_zero,one_mul,zero_mul,add_zero]
    exact a
  linarith only [mul_lt_mul_of_pos_left b e,mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr m.2)]

def shift (f : Frame R3) (O : R3) (t : ℝ) := O+t • f.N

theorem along (axis : f.e = Frame.direction M.normal) (atO : inner ℝ O M.normal = M.offset)
    (n : 0 < ‖M.normal‖) (t : ℝ) :
    inner ℝ (shift f O t) M.normal = M.offset := by
  have g : inner ℝ f.N M.normal = 0 := by
    conv_lhs => rhs; rw [Frame.dir_eq n,← axis]
    rw [real_inner_smul_right,f.Ne,mul_zero]
  rw [shift,inner_add_left,real_inner_smul_left,atO,g,mul_zero,add_zero]

theorem dist_shift (f : Frame R3) (O P : R3) (z t : ℝ) :
    (⟨f,shift f O t,z⟩ : Gate R3).dist P = (⟨f,O,z⟩ : Gate R3).dist P := by
  change inner ℝ (P-shift f O t) f.e = inner ℝ (P-O) f.e
  rw [shift,inner_sub_left,inner_sub_left,inner_add_left,real_inner_smul_left,f.Ne,mul_zero,add_zero]

def pole (f : Frame R3) (O P Q : R3) (z : ℝ) :=
  inner ℝ ((⟨f,O,z⟩ : Gate R3).crossing P Q-O) f.N

theorem pole_shift (f : Frame R3) (O P Q : R3) (z t : ℝ) :
    pole f (shift f O t) P Q z = pole f O P Q z-t := by
  unfold pole Gate.crossing Gate.weight
  rw [dist_shift,dist_shift,inner_sub_left,inner_sub_left,shift,inner_add_left,real_inner_smul_left,
    f.NN,mul_one,sub_add_eq_sub_sub]

theorem displaced (f : Frame R3) (O P Q : R3) (z : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), pole f (shift f O t) P Q z ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  rcases lt_or_ge 0 (pole f O P Q z) with l|l
  · filter_upwards [(gt_mem_nhds l : ∀ᶠ t in 𝓝 (0:ℝ), t < pole f O P Q z).filter_mono
      nhdsWithin_le_nhds] with t u
    rw [pole_shift]
    exact (sub_pos.mpr u).ne'
  · filter_upwards [h] with t u
    rw [pole_shift]
    exact (sub_neg.mpr (l.trans_lt u)).ne

end Flow

end
end Voronoi.Exposure
