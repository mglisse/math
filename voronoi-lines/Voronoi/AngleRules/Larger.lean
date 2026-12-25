import Voronoi.AngleRules.Single

/-!
# If a row has two neighbors the offsets are in the larger class
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

namespace Trial
variable (s : Trial W F f L ε K θ H X)
include s

theorem ordered (xb : (x,b) ∈ W) (xd : (x,d) ∈ W) (p : offset L d < offset L b) :
    statistic f L θ b < statistic f L θ d := by
  rcases lt_trichotomy (statistic f L θ b) (statistic f L θ d) with t|e|t
  · exact t
  · have eq := s.inj (snd (s.sub xb)) (snd (s.sub xd)) e
    subst d
    exact (lt_irrefl _ p).elim
  exact (p.not_ge (s.reverse_offset xd xb t).le).elim

theorem unequal (xb : (x,b) ∈ W) (xd : (x,d) ∈ W)
    (bd : statistic f L θ b < statistic f L θ d) :
    Moment F f L ε K θ H X (ratioAt f L θ) 1 := by
  rcases s.division with l|⟨a,u⟩
  · obtain ⟨_,ab,p⟩ := s.ref xb
    exact ((s.far s.basic ab (s.sub xb) (s.sub xd) p bd (s.lower (s.sub xb))).not_ge
      (l (s.sub xb))).elim
  exact s.single a u

theorem unit_jump (xb : (x,b) ∈ W) (xd : (x,d) ∈ W)
    (bd : statistic f L θ b < statistic f L θ d) : K*(ε*H x d*θ) < offset L b := by
  have p := mul_le_mul_of_nonneg_right s.basic.large
    (mul_pos (mul_pos s.basic.pos (s.center (s.sub xd)).pos) s.pos).le
  have q := s.large_offset xb xd bd
  unfold jump at p q
  linarith only [q,p,mul_pos (mul_pos s.basic.pos (s.center (s.sub xd)).pos) s.pos]

end Trial

end
end Voronoi.AngleRules
