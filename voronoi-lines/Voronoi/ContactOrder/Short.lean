import Voronoi.ContactOrder.ShortCount

/-!
# The graph estimate for short initial chords
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Short

namespace ListData
def data (P : ListData S b K) (e : Edge S) (a : Bool) : Data :=
  point S (site e a) (P.base e)

theorem data_dist (P : ListData S b K) (e w : Edge S) (a c : Bool) :
    dist (P.data e a) (P.data w c) =
      max ‖P.Q e a-P.Q w c‖ ‖P.N e a-P.N w c‖ := by
  rw [Prod.dist_eq, dist_eq_norm,dist_eq_norm]; rfl

namespace Valid
variable (u : P.Valid H L)
include u

theorem data_close (h : e ∈ H) (a) : dist (P.data e false) (P.data e a) ≤ P.D e := by
  cases a
  · rw [dist_self]; exact (u.positive h).le
  · rw [P.data_dist,norm_sub_rev (P.Q e false)]
    exact max_le le_rfl (u.across h false)

theorem next_to (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) :
    dist (P.data e false) (P.data w false) ≤ P.D e+P.A.core+P.D w := by
  have t : dist (P.data e a) (P.data w a) ≤ P.A.core := u.adjacent a _ h _ g p
  linarith only [u.data_close h a,u.data_close g a,t,
    dist_triangle (P.data e false) (P.data e a) (P.data w a),
    dist_triangle_right (P.data e false) (P.data w false) (P.data w a)]

theorem adjacent_at (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) :
    ‖P.Q e a-P.Q w a‖ ≤ P.A.core ∧ ‖P.N e a-P.N w a‖ ≤ P.A.core := by
  have t : dist (P.data e a) (P.data w a) ≤ P.A.core := u.adjacent a _ h _ g p
  rwa [P.data_dist,max_le_iff] at t

theorem group (ps : 0 < s) {d K' : ℝ} (pack : Spatial.Packing Data (K'+1) n)
    (wide : 2*d+P.A.core ≤ K'*s) (cap : ∀ e ∈ H, P.D e ≤ d)
    (pay : ∀ F ⊆ H, ∀ e ∈ F, (∀ w ∈ F,
      dist (P.data w false) (P.data e false) ≤ s) → Cheap F C) :
    Cheap H (C*(2*(n*2))) := by
  refine boxes (f:=fun z => P.data z false) ps pack ?_ ?_
  · intro a e h w g t
    linarith only [u.next_to h g t,wide,cap e h,cap w g]
  · rintro F sub ⟨e,m⟩ l
    exact pay F sub e m (fun w h => l _ h _ m)

theorem tiny (M : Motion χ) (Z : Angles χ) (ps : 0 < s)
    (pack : Spatial.Packing Data (3+1) n)
    (gap : 24*Z.K ≤ K/16) (large : 25*100 ≤ Z.δ*(K/16))
    (many : need M Z+need M Z ≤ b) (near : P.A.core ≤ s)
    (later : ∀ k, 2*s ≤ scale Z.δ*P.A.lo k) (cap : ∀ e ∈ H, P.D e ≤ s) :
    Cheap H (fee M Z (need M Z) L (levels S.n)*(2*(n*2))) := by
  refine u.group ps pack (by linarith only [near]) cap ?_
  intro F sub e h close
  have both (w) (m : w ∈ F) (k) (a) : ‖P.Q w a-P.Q e false‖ ≤ scale Z.δ*P.A.lo k ∧
      ‖P.N w a-P.N e false‖ ≤ scale Z.δ*P.A.lo k := by
    rw [← max_le_iff,← P.data_dist]
    linarith only [u.data_close (sub m) a,cap w (sub m),close w m,later k,
      dist_triangle_left (P.data w a) (P.data e false) (P.data w false)]
  have t : Cluster P F (P.Q e false) (P.N e false) Z.δ :=
    ⟨u.unit (sub h) false,Z.pos,Z.small,fun w m k a => (both w m k a).1,
      fun w m k a => (both w m k a).2,
      fun w m k => by linarith only [cap w (sub m),ps,later k]⟩
  exact t.count M Z (u.sub sub) gap large many

end Valid
end ListData

end
end Voronoi.ContactOrder
