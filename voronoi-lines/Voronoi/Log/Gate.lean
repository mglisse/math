import Voronoi.Log.TwoSides
import Voronoi.Exponent.LineSweep

/-!
# An affine plane through the projection center cuts the open chords
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

structure Gate (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : Frame E
  O : E
  low : ℝ

namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {P Q X Y : E} {u v t L H : ℝ} {S : Set E}

noncomputable def dist (G : Gate E) (P : E) := inner ℝ (P-G.O) G.f.e
noncomputable def weight (G : Gate E) (P Q : E) := G.dist P / (G.dist P-G.dist Q)
noncomputable def point (P Q : E) (u : ℝ) := (1-u) • P + u • Q
noncomputable def crossing (G : Gate E) (P Q : E) := point P Q (G.weight P Q)
noncomputable def height (G : Gate E) (P Q : E) :=
  (1-G.weight P Q)*‖P‖^2 + G.weight P Q*‖Q‖^2

structure Cuts (G : Gate E) (P Q : E) : Prop where
  pos : 0 < G.dist P
  neg : G.dist Q < 0

def Clear (G : Gate E) (P : E) := P ≠ G.O ∧ radial G.O P ≠ G.f.N

noncomputable def proj (G : Gate E) (P : E) : ℂ :=
  Complex.equivRealProdCLM.symm (G.f.stereo (radial G.O P))

theorem dist_point (G : Gate E) (P Q : E) (u : ℝ) :
    G.dist (point P Q u) = (1-u)*G.dist P+u*G.dist Q := by
  simp only [point,dist,inner_sub_left,inner_add_left,real_inner_smul_left]
  ring

theorem Cuts.margin (h : G.Cuts P Q) : 0 < G.dist P-G.dist Q :=
  sub_pos.mpr (h.neg.trans h.pos)

theorem Cuts.open_seg (h : G.Cuts P Q) : G.weight P Q ∈ Set.Ioo 0 1 :=
  ⟨div_pos h.pos h.margin,(div_lt_one h.margin).mpr (by linarith only [h.neg])⟩

theorem Cuts.at_zero (h : G.Cuts P Q) : G.dist (G.crossing P Q) = 0 := by
  rw [crossing,dist_point,weight]
  field_simp [h.margin.ne']
  ring

theorem Cuts.only (h : G.Cuts P Q) (eq : G.dist (point P Q u) = 0) : G.weight P Q = u := by
  rw [dist_point] at eq
  rw [weight,div_eq_iff h.margin.ne']
  linarith

theorem vertical (G : Gate E) (P : E) :
    inner ℝ (radial G.O P) G.f.e = ‖P-G.O‖⁻¹ * G.dist P := by
  rw [radial,real_inner_smul_left,dist]

theorem clear_of (n : G.dist P ≠ 0) : G.Clear P := by
  have ne : P ≠ G.O := by rintro rfl; simp [dist] at n
  refine ⟨ne,?_⟩
  intro eq
  have fail := G.vertical P
  rw [eq,G.f.Ne] at fail
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))) n) fail.symm

theorem clear_pole (ne : P ≠ G.O) (side : inner ℝ (P-G.O) G.f.N ≤ 0) :
    G.Clear P := by
  refine ⟨ne,?_⟩
  intro eq
  have h := congrArg (fun x => inner ℝ x G.f.N) eq
  simp only [radial,real_inner_smul_left,real_inner_self_eq_norm_sq,G.f.normN,one_pow] at h
  have l := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg (P-G.O))) side
  exact zero_lt_one.not_ge (h ▸ l)

theorem Clear.factor (m : G.Clear P) :
    ∃ c : ℝ, 0 < c ∧ (G.proj P).im = c * G.dist P := by
  let R := radial G.O P
  have n : ‖R‖ = 1 := radial_norm m.1
  have ne : R ≠ G.f.N := m.2
  have nn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have den : 0 < 1-inner ℝ R G.f.N := by
    have e := sq_pos_of_pos nn
    rw [norm_sub_sq_real,n,G.f.normN] at e
    linarith
  refine ⟨‖P-G.O‖⁻¹ / (1-inner ℝ R G.f.N),
    div_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr m.1))) den,?_⟩
  change inner ℝ (radial G.O P) G.f.e / (1-inner ℝ R G.f.N) = _
  rw [vertical]
  ring

theorem Clear.sign (m : G.Clear P) :
    (0 ≤ (G.proj P).im ↔ 0 ≤ G.dist P) ∧ ((G.proj P).im ≤ 0 ↔ G.dist P ≤ 0) ∧
    ((G.proj P).im = 0 ↔ G.dist P = 0) := by
  obtain ⟨c,pos,eq⟩ := m.factor
  rw [eq]
  exact ⟨mul_nonneg_iff_of_pos_left pos,by rw [← mul_zero c, mul_le_mul_iff_right₀ pos, mul_zero],
    mul_eq_zero.trans (or_iff_right pos.ne')⟩

theorem Clear.injective (h : G.Clear P) (k : G.Clear Q)
    (eq : G.proj P = G.proj Q) :
    radial G.O P = radial G.O Q :=
  G.f.stereo_inj (radial_norm h.1) h.2 (radial_norm k.1) k.2
    (Complex.equivRealProdCLM.symm.injective eq)

theorem continuous (G : Gate E) : ContinuousOn G.proj {P | G.Clear P} := by
  have h := (continuous_id.sub (continuous_const (y:=G.O))).continuousOn
    (s:={P | G.Clear P})
  have c : ContinuousOn (radial G.O) {P | G.Clear P} :=
    (h.norm.inv₀ (fun _ m => norm_ne_zero_iff.mpr (sub_ne_zero.mpr m.1))).smul h
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (G.f.stereo_cont.comp c (fun _ m => ⟨radial_norm m.1,m.2⟩))

end Gate

end Voronoi.Log
