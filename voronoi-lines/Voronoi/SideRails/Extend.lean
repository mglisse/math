import Voronoi.SideRails.Terminal

/-!
# A segment outside the slicing sphere
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

namespace End

variable (p : End A B i j f O L) (q : End A B k l f O L)

def segment := rail (A i) f O '' Set.Icc p.base (2*L)

theorem joined : JoinedIn p.segment p.tip (rail (A i) f O (2*L)) := by
  have b := p.limits.2.1.le
  have c := (convex_Icc (𝕜:=ℝ) p.base (2*L)).isPathConnected (Set.nonempty_Icc.mpr b)
  have w := (c.joinedIn _ (Set.left_mem_Icc.mpr b) _ (Set.right_mem_Icc.mpr b)).map
    (rail_continuous (A i) f O)
  rwa [p.at_s] at w

theorem limits_of (m : P ∈ p.segment) : p.base ≤ along f O P ∧ along f O P ≤ 2*L := by
  obtain ⟨t,z,rfl⟩ := m
  rw [station p.dir]
  exact z

theorem farther (h : p.base < t) (w : t ≤ 2*L) :
    L^2 < lift f O L (rail (A i) f O t) ∧ |up f O (rail (A i) f O t)| ≤ L/4 := by
  have d := p.pos
  have b := p.before
  have e : lift f O L (rail (A i) f O (along f O ((A i).foot p.Z))) < L^2 := by
    rw [point_at p.dir]
    exact p.early.small d (by linarith only [b,d])
  have v : lift f O L (rail (A i) f O p.base) = L^2 := by rw [p.at_s]; exact p.meet
  refine ⟨beyond p.early_lt h e v,shallow d b p.limits.1.le w h.le ?_ ?_⟩
  · rw [point_at p.dir]
    linarith only [p.early.low,b,d]
  rw [p.at_s]
  exact p.limits.2.2

theorem apart (u : Support A B k l f O L P X)
    (h : p.base < t) (w : t ≤ 2*L) : chart f O (rail (A i) f O t) ≠ chart f O P :=
  let v := p.farther h w
  u.off p.pos v.2 v.1 (on_line ..)

theorem clear_of (u : Support A B k l f O L P X) (m : Q ∈ p.segment)
    (d : i ≠ k) (g : j ≠ l) : chart f O Q ≠ chart f O P := by
  obtain ⟨t,z,rfl⟩ := m
  rcases z.1.eq_or_lt with rfl|h
  · rw [p.at_s]
    exact p.support.projected_ne u p.pos d g
  exact p.apart u h z.2

end End

end
end Voronoi.SideRails
