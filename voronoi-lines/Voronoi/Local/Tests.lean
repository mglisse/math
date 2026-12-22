import Voronoi.Local.Order

/-!
# Using the spatial order with a varying scale
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations
variable {B : Stations.Data S.label} {m₀ : ℕ}

namespace Layout
variable (v : Layout S c ε η J B C₀)
include v

theorem blocks (V : Motion) (pack : Spatial.Packing R3 3 m) (q : ℕ) (test : AngleTest (χ:=none) c n f)
    (u : Spacing 2 ε M) (O : R3)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.inUnits O one_pos).Q i x‖ ≤ 201*B.size i)
    (A₁ : Nearest.Series (S.inUnits O one_pos) B.size (steps V (choices m n)) M) :
    Sparse univ A₁.record q (price V (pay m n f) (levels S.n)) := by
  have t := Scales.fine v.setup
  let T := S.inUnits O one_pos
  refine breakup (S:=T) V q t.pe (t.ec.trans t.cap) u.big u.jump (fun _ m => v.positive m) size
    (PinAt T B ε) ?_ ?_ A₁
  · intro s i x y z k hit hz h small earlier low
    have r := v.positive earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro w b
    exact ((T.L w).sizes (T.X k)).1.trans
      (by change ‖T.Q k w‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of b),low,r])
  intro s U F sub gap cover
  refine v.pin_test pack q test O s U ?_ cover
  intro i j lt r mr l ml
  exact (mul_le_mul_of_nonneg_right u.high (v.positive (sub _ mr)).le).trans (gap lt _ mr _ ml).le

theorem tasks (V : Motion) (pack : Spatial.Packing R3 3 m) (test : AngleTest (χ:=none) c n f)
    (g₀ : Spacing 2 ε M) :
    Tasks S id B.size (fun _ => True) (levels S.n) (steps V (choices m n))
      (price V (pay m n f)) M := by
  have gauge : Gauge S id B.size :=
    ⟨fun _ h => v.positive h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.size _ h)⟩
  refine ⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩
  intro i _ x _ I sub fit A
  refine (v.sub sub).blocks V pack _ test g₀ (S.Q i x) ?_ A
  intro j hj y hy
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

end Layout

end
end Voronoi.Local
