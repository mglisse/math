import Voronoi.Stations.Move

/-!
# The graph with both tested contacts nearby
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}

structure Records (S : Sample R3 χ) (B : Data S.label) (ε s : ℝ)
    (F : S.label → S.label → Prop) (A₀ : Fin n → S.label → S.label → Finset S.label)
    (u₀ v₀ : Bool) : Prop where
  sides : ∃ side : S.label → Prop, ∀ ⦃x y⦄, F x y → side x ∧ ¬side y
  pin : ∀ r ⦃x y⦄, F x y → Pin S (ε/100000) s (B.size (A₀ r x y)) (A₀ r x y) x y x
  first : ∀ r ⦃x y⦄, F x y → B.code (A₀ r x y) x = u₀
  last : ∀ r ⦃x y⦄, F x y → B.code (A₀ r x y) y = v₀

structure Rows (S : Sample R3 χ) (B : Data S.label) (ε J s : ℝ)
    (F : S.label → S.label → Prop) (A₀ : Fin n → S.label → S.label → Finset S.label)
    (u₀ v₀ : Bool) : Prop extends Records S B ε s F A₀ u₀ v₀ where
  tiny : ∀ r ⦃x y⦄, F x y → 1000000*s ≤ B.diam (A₀ r x y)
  earlier : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z v⦄, F x y → F z v →
    Earlier S J B (A₀ r x y) (A₀ r' z v)

private theorem close_bound (a₀ : ‖X‖ ≤ s) (a₁ : ‖Y‖ ≤ s) (small : 1000000*s ≤ D) :
    10*‖X-Y‖ ≤ D := by linarith only [norm_sub_le X Y,a₀,a₁,small,norm_nonneg X]

namespace Rows
variable (d₀ : Rows S B ε J s F A₀ u₀ v₀) (p₀ : Board S c ε η J B)
include d₀

theorem left {r r' : Fin n} (lt : r < r') (e : F x y) (l : F x z) :
    Check S J B (A₀ r x y) (A₀ r' x z) x u₀ := by
  have a₀ := d₀.pin r e
  have a₁ := d₀.pin r' l
  exact ⟨a₀.hit.mem,a₁.hit.mem,a₀.hit.left,a₁.hit.left,d₀.first r e,d₀.first r' l,
    close_bound a₁.near a₀.near (d₀.tiny r e),close_bound a₀.near a₁.near (d₀.tiny r' l),
    d₀.earlier lt e l⟩

include p₀
theorem angular : First S (Angular.axes B.frame u₀) c (ε/100000) (η/100000) J s
    B.size F A₀ := by
  refine ⟨Scales.fine p₀.setup,p₀.aligned,p₀.cap,p₀.report,d₀.sides,d₀.pin,
    fun _ _ lt _ _ h => (d₀.left lt h h).radius p₀,?_⟩
  intro r r' lt x y z e l
  have a₀ := d₀.left lt e l
  exact ((a₀.turn p₀).move a₀.mem).ordered a₀.mem (p₀.pl a₀.mem) p₀.setup.tiny
    p₀.setup.pos (p₀.fit _ a₀.mem)

variable (hi : s ≤ H)
  (near : ∀ r ⦃x y⦄, F x y → ‖S.Q (A₀ r x y) y‖ ≤ H)
  (small : ∀ r ⦃x y⦄, F x y → 1000000*H ≤ B.diam (A₀ r x y))
include hi near small

theorem right {r r' : Fin n} (lt : r < r') (e : F x y) (l : F z y) :
    Move S (Angular.axes B.frame v₀) (B.length (A₀ r x y)) (A₀ r x y) x (A₀ r' z y) z := by
  have a₀ := d₀.pin r e
  have a₁ := d₀.pin r' l
  have h : Check S J B (A₀ r x y) (A₀ r' z y) y v₀ :=
    ⟨a₀.hit.mem,a₁.hit.mem,a₀.hit.right,a₁.hit.right,d₀.last r e,d₀.last r' l,
      close_bound (near r' l) (near r e) (small r e),
      close_bound (near r e) (near r' l) (small r' l),d₀.earlier lt e l⟩
  have low := (small r e).trans (p₀.first _ a₀.hit.mem)
  refine (h.turn p₀).replace h.mem h.last (h.radius p₀) (p₀.pl h.mem) ?_ ?_
  · linarith only [low,hi,a₀.near,near r e,norm_nonneg (S.Q (A₀ r x y) x),
      norm_sub_le (S.Q (A₀ r x y) y) (S.Q (A₀ r x y) x)]
  linarith only [low,hi,a₁.near,near r' l,norm_nonneg (S.Q (A₀ r' z y) z),
    norm_sub_le (S.Q (A₀ r' z y) y) (S.Q (A₀ r' z y) z)]

theorem both (test : AngleTest (χ:=χ) c n f) (q : ℕ) : Sparse univ F q (f (levels S.n)) := by
  refine (d₀.angular p₀).both test ?_ q
  intro i j lt x y z u v
  have a := d₀.left lt u u
  have r := d₀.right p₀ hi near small lt u u
  have t := ((a.turn p₀).move a.mem).agree r a.mem (p₀.pl a.mem)
  rw [t]
  exact (d₀.right p₀ hi near small lt u v).ordered a.mem (p₀.pl a.mem) p₀.setup.tiny
    p₀.setup.pos (p₀.fit _ a.mem)

end Rows

end
end Voronoi.Stations
