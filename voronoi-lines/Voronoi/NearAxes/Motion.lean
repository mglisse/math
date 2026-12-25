import Voronoi.NearAxes.Contacts

/-!
# One observation read at both origins
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

theorem both_close (band : ContactOrder.band S) (a : S.Hit i x y) (b : S.Hit k u v)
    (adj : dist (point S x i) (point S u k) ≤ 4*c*t)
    (d₀ : chord S i x y ≤ c*t) (d₁ : chord S k u v ≤ c*t) :
    Close S i x y (origin S k u v) (normal S k u) c t ∧
    Close S i x y (S.Q i x) (normal S k u) c t := by
  have cmp (O : R3) (far : dist (point S x i) (O,normal S k u) ≤ 5*c*t) :
      Close S i x y O (normal S k u) c t := by
    intro l h
    linarith only [dist_triangle_left (point S l i) (O,normal S k u) (point S x i),
      side band a h,far,d₀,chord_pos a]
  constructor
  · apply cmp
    linarith only [dist_triangle (point S x i) (point S u k) (origin S k u v,normal S k u),
      adj,moved_dist b,d₁]
  apply cmp
  rw [Prod.dist_eq] at adj ⊢
  change max (dist (S.Q i x) (S.Q i x)) (dist (normal S i x) (normal S k u)) ≤ _
  rw [dist_self]
  have w : dist (normal S i x) (normal S k u) ≤ 4*c*t := (max_le_iff.mp adj).2
  exact max_le (by linarith only [chord_pos a,d₀]) (by linarith only [w,chord_pos a,d₀])

theorem two (g : Fine p c) (band : ContactOrder.band S) (a : Seen S i j x y c)
    (b : S.Hit k u v)
    (adj : dist (point S x i) (point S u k) ≤ 4*c*len S i j x)
    (d₀ : chord S i x y ≤ c*len S i j x) (d₁ : chord S k u v ≤ c*len S i j x)
    (N : f.N = normal S k u) (T : ‖heading S i j x-f.T‖ ≤ 5*c)
    (lo : A ≤ len S i j x/8) (hi : 8*len S i j x ≤ C) :
    Sectors.Sight (here S (origin S k u v)) p f A C j x y ∧
    Sectors.Sight (here S (S.Q i x)) p f A C j x y := by
  obtain ⟨l,r⟩ := both_close band a.core b adj d₀ d₁
  rw [← N] at l r
  exact ⟨sight a band g l T lo hi,sight a band g r T lo hi⟩

end
end Voronoi.NearAxes
