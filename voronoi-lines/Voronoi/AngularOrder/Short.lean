import Voronoi.AngularOrder.Long
import Voronoi.AngularOrder.Centers

/-!
# A common angular time fixes the band on all three pairs
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}

theorem order (c : Cells u f true I O (normalAt f) g) (a : ∀ i ∈ I, Bend.Big f i)
    (mi : i ∈ I) (mj : j ∈ I) (h : f.R.short i = f.R.short j)
    (l : cell g f true (normalAt f) i ≤ cell g f true (normalAt f) j) :
    Guard.band S j ≤ Guard.band S i := by
  have b : Bend.Both f i j := ⟨c.mem mi,c.mem mj,a _ mi,a _ mj,h⟩
  apply b.radius
  have d : delta f false i j ≤ 4*error f true i := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (c.bounds mi).1 (by norm_num : (0:ℝ) ≤ 4))
    have y := c.comparable mi mj l
    rwa [dist_eq_norm] at y
  have r := S.positive_r _ (c.mem mi)
  have w : S.r i * error f true i = size f true i := mul_div_cancel₀ _ r.ne'
  linarith only [mul_le_mul_of_nonneg_left d r.le,w,room_scale u f (c.mem mi),
    mul_le_mul_of_nonneg_right u.one (Rings.positive f true i).le,
    Rings.positive f true i]

theorem local_price (c : Cells u f true I O (normalAt f) g)
    (a : ∀ i ∈ I, Bend.Big f i) (z : Needle.Prices S f.t f.R n)
    (o : Branches.Traversal w) : f.R.Local I (w ∘ cell g f true (normalAt f)) n := by
  apply Sight.local_bands (z.band.sub c.mem)
  intro b i mi j mj h eq
  simp only [Function.comp_apply] at eq
  have l := le_antisymm (o.between le_rfl eq.le eq.ge) (o.between le_rfl eq.ge eq.le)
  cases b with
  | none => exact le_antisymm (order c a mj mi h.symm l.ge) (order c a mi mj h l.le)
  | some e => exact (c.same mi mj h l.le).1

end
end Voronoi.AngularOrder
