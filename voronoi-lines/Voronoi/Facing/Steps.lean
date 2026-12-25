import Voronoi.Facing.Outer

/-!
# Every edge in the selected steps uses the same frame
-/

namespace Voronoi.Facing

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
open Breadth.Steps
variable {d₀ : Steps S c ε η J s w F (n*2+1)}

theorem Directional.read (h : Directional d₀ V) (g : WideGap c κ K) (high : 100*c ≤ δ)
    {r b : Fin n} {o : ℝ} (f₀ : Edges S F)
    (inn : ∀ a ∈ d₀.block b, dist a o ≤ ρ)
    (pr : 0 < ρ) (jump : K*ρ ≤ L)
    (out : ∀ a ∈ d₀.block r, dist a o ∈ Set.Icc L H)
    (axis : f.N = d₀.axis b f₀)
    (dir : f.e = (S.L (d₀.which (pair b 1) f₀)).u)
    (side : 0 ≤ inner ℝ f.T (toward V (decide (r ≤ b))))
    (e : Edges S F) :
    ‖Polar.ray f.N (S.X (d₀.row (pair r 0) e))-f.T‖ < δ := by
  let X := normal S (d₀.row (pair r 0) e) (d₀.which (pair r 0) e)
  have l := d₀.pin (pair b 0) e
  have v := d₀.pin (pair b 1) f₀
  have a := d₀.pin (pair r 0) e
  have pc := d₀.setup.pos
  have before (u : r ≤ b) : pair r 0 < pair b 1 := by
    rcases u.eq_or_lt with rfl|u
    · exact inside _
    exact Ribbon.later u _ _
  have after (u : ¬ r ≤ b) : pair b 1 < pair r 0 := Ribbon.later (not_le.mp u) _ _
  have link : c*‖X-f.N‖ ≤ dist (d₀.t (pair r 0) e) (d₀.t (pair b 1) f₀) ∧
      dist (d₀.t (pair r 0) e) (d₀.t (pair b 1) f₀) ≤ ‖X-f.N‖ := by
    rw [axis]
    by_cases u : r ≤ b
    · exact (d₀.order (before u) e f₀).control pc
    rw [norm_sub_rev,dist_comm]
    exact (d₀.order (after u) f₀ e).control pc
  obtain ⟨len,near,_⟩ := g.control pc (inn _ (d₀.mem b 0 e)) (inn _ (d₀.mem b 1 f₀))
    pr jump (out _ (d₀.mem r 0 e)) link
  refine outer d₀.setup high a ((S.positive_d _ a.hit.mem).trans_le (d₀.size _ a.hit.mem))
    l (d₀.size _ l.hit.mem) ?_ (h.move (inside b) e f₀) near len ?_ ?_ ?_
    (unit_toward _ h.unit) ?_ side
  · rw [axis]
    exact d₀.order (inside b) e f₀
  · rw [axis]
    exact d₀.cap _ a.hit.mem _ a.mem _ v.hit.mem _ v.mem
  · rw [axis]
    by_cases u : r ≤ b
    · exact .inl (d₀.order (before u) e f₀).move
    exact .inr (d₀.same ((inside b).trans (after u)) e)
  · rw [dir]
    exact d₀.dir _ a.hit.mem _ a.mem _ v.hit.mem _ v.mem
  rw [axis]
  by_cases u : r ≤ b
  · simpa only [toward,decide_eq_true u,↓reduceIte,inner_sub_right,h.value,Steps.axis]
      using h.incline (before u) e f₀
  rw [norm_sub_rev]
  simp only [toward,decide_eq_false u,Bool.false_eq_true,↓reduceIte,inner_neg_left,
    inner_sub_right,neg_sub_neg,Steps.axis]
  simpa only [h.value] using h.incline (after u) f₀ e

end
end Voronoi.Facing
