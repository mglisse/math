import Voronoi.Bundle.Visit

/-!
# Applying the angular test to either direction of change
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

open Height Polar

abbrev Edges (S : Sample R3 χ) (F : S.label → S.label → Prop) :=
  {e : S.label × S.label // F e.1 e.2}

abbrev Rows (S : Sample R3 χ) (F : S.label → S.label → Prop) (n : ℕ) :=
  Fin n → Edges S F → Finset S.label

/-- Uniform smallness of the contact relative to the tilt, in units
of distance from the origin. -/
structure Seen (S : Sample R3 χ) (δ : ℝ) (N : R3) (i : Finset S.label) (x y : S.label) : Prop
    extends Pose S i where
  hit : S.Hit i x y
  near : ‖view S i-N‖ ≤ δ/2
  small : 402*aperture S i ≤ δ*‖view S i-N‖

theorem Seen.polar (p : Seen S δ N i x y) (n : ‖N‖ = 1) (d : 0 < δ) (k : δ ≤ 1) :
    Witness S N δ i x y ∧
    ‖view S i-N‖/2 ≤ β S N i ∧ β S N i ≤ 2*‖view S i-N‖ := by
  have chord : ‖S.X i - ‖S.X i‖ • N‖ = ‖S.X i‖ * ‖view S i-N‖ := by
    have e := norm_smul ‖S.X i‖ (view S i - N)
    rw [smul_sub,← p.rep, Real.norm_of_nonneg p.length.le] at e
    exact e
  have a : ‖S.X i - ‖S.X i‖ • N‖ ≤ ‖S.X i‖/2 := by
    rw [chord]
    linarith only [mul_le_mul_of_nonneg_left p.near p.length.le,
      mul_le_mul_of_nonneg_left k p.length.le]
  have low : ‖S.X i‖*‖view S i-N‖ ≤ 2*‖S.W N i‖ := by
    rw [← chord]
    exact Grouping.horizontal_lower n p.length rfl (by linarith only [a,p.length])
  have high : ‖S.W N i‖ ≤ ‖S.X i‖*‖view S i-N‖ :=
    (Grouping.offset_horizontal n _ _).trans_eq chord
  have z : ‖S.X i‖/2 ≤ S.Z N i := by
    have o := (Grouping.offset_height n _ _).trans a
    unfold Sample.Z
    linarith only [(abs_le.mp o).1]
  have h := (half_pos p.length).trans_le z
  have l : ‖view S i-N‖/2 ≤ β S N i := by
    rw [Sample.beta,le_div_iff₀ h]
    have zz : S.Z N i ≤ ‖S.X i‖ := (le_abs_self _).trans (z_bound n _)
    linarith only [low,mul_le_mul_of_nonneg_right zz (norm_nonneg (view S i-N))]
  have r : β S N i ≤ 2*‖view S i-N‖ := by
    rw [Sample.beta,div_le_iff₀ h]
    linarith only [high,mul_le_mul_of_nonneg_right z (norm_nonneg (view S i-N))]
  have v : 0 < ‖view S i-N‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [p.ap] : 0 < 402*aperture S i)
      p.small) d.le
  refine ⟨⟨p.hit,h,(half_pos v).trans_le l,by linarith only [r,p.near],?_⟩,l,r⟩
  intro u hu
  have gap := mul_le_mul_of_nonneg_left p.small p.length.le
  rw [mul_left_comm,p.spread] at gap
  change ‖S.Q i u‖ ≤ δ*‖S.W N i‖
  linarith only [p.size u (p.hit.mem_of hu),gap,mul_le_mul_of_nonneg_left low d.le]

theorem angular (P : Angles χ) (q : ℕ) (n : ‖N‖ = 1) (dir : Bool)
    (w : Rows S F (P.atQ 0).b)
    (ok : ∀ t e, Seen S (P.atQ 0).δ N (w t e) e.val.1 e.val.2)
    (growth : ∀ t u, t < u → ∀ e f, Gain dir (4*(P.atQ 0).K)
      ‖view S (w t e)-N‖ ‖view S (w u f)-N‖) :
    Sparse univ F q (P.labels (levels S.n)) := by
  let p := P.atQ q
  let z (t : Fin p.b) := univ.image (w t)
  have a (t e) := (ok t e).polar n p.pos p.small
  refine p.chain (k:=1) (R:=p.K) (dir:=dir) (P.bound q S) n
    (by linarith only [p.large]) (by decide) (by simp) (by simp) z ?_ ?_ ?_
  · intro t u adj i hi j hj
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    obtain ⟨f,_,rfl⟩ := mem_image.mp hj
    have l := growth t u (Fin.lt_def.mpr (by omega)) e f
    change Gain dir (4*p.K) _ _ at l
    cases dir
    · change 4*p.K*_ ≤ _ at l
      change p.K*_ ≤ _
      linarith only [l,(a t e).2.1,mul_le_mul_of_nonneg_left (a u f).2.2
        (by linarith only [p.large] : 0 ≤ p.K)]
    change 4*p.K*_ ≤ _ at l
    change p.K*_ ≤ _
    linarith only [l,(a u f).2.1,mul_le_mul_of_nonneg_left (a t e).2.2
      (by linarith only [p.large] : 0 ≤ p.K)]
  · intro t i m
    obtain ⟨e,_,rfl⟩ := mem_image.mp m
    exact (a t e).1.pos
  intro x y g t
  let e : Edges S F := ⟨(x,y),g⟩
  exact ⟨w t e,mem_image_of_mem _ (mem_univ _),(a t e).1⟩

end
end Voronoi.Bundle
