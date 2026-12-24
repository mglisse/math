import Voronoi.AngularOrder.Cells

/-!
# A fixed center for a short pair with small chord ratio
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

theorem small_angle (mi : i ∈ S.M) (mj : j ∈ S.M) (w : f.R.short i = f.R.short j)
    (a : Bend.Small f i) (b : Bend.Small f j) :
    dist (normalAt f i) (normalAt f j) ≤ 16*(error f false i + error f false j) := by
  have x : f.H i ≤ size f false i :=
    a.trans (Bend.sooner f mi (by decide : (950:ℤ) ≤ 955))
  have y : f.H j ≤ size f false j :=
    b.trans (Bend.sooner f mj (by decide : (950:ℤ) ≤ 955))
  have r := S.positive_r _ mi
  have q := S.positive_r _ mj
  apply le_of_mul_le_mul_left _ (mul_pos r q)
  rw [dist_eq_norm]
  change S.r i*S.r j*delta f false i j ≤ _
  have g : S.r i * error f false i = size f false i := mul_div_cancel₀ _ r.ne'
  have h : S.r j * error f false j = size f false j := mul_div_cancel₀ _ q.ne'
  linarith only [Mast.angle mi mj w,mul_le_mul_of_nonneg_left (x.trans_eq g.symm) q.le,
    mul_le_mul_of_nonneg_left (y.trans_eq h.symm) r.le]

/-- Minimize the angular error on the actual observations of this
short pair. Both counts can use actual normals as their vectors. -/
theorem centers (u : Test p) (z : I ⊆ S.M) (a : ∀ i ∈ I, Bend.Small f i)
    (w : Knows I (fun i => (f.R.short i,tag i)) (Guard.band S)) (l : 1 ≤ n) :
    Sight.SupplyTest I f.R tag (Guard.band S) (normalAt f) (radius u f false) h n := by
  let c := f.R.short
  have v (x) (m : x ∈ I.image c) : (cl I c x).Nonempty := by
    obtain ⟨i,y,rfl⟩ := mem_image.mp m
    exact ⟨i,Tickets.self _ y⟩
  choose! r t b using fun x m => exists_min_image (cl I c x) (error f false) (v x m)
  have size : units I c tag ≤ units I c tag * n := Nat.le_mul_of_pos_right _ l
  refine .inl ⟨normalAt f ∘ r ∘ c,?_,(Lanes.reduce ?_).trans size,(Lanes.reduce ?_).trans size⟩
  · intro i m
    obtain ⟨k,q⟩ := mem_cl.mp (t _ (mem_image_of_mem c m))
    have y := b _ (mem_image_of_mem c m) i (Tickets.self _ m)
    have d := small_angle (z k) (z m) q (a _ k) (a _ m)
    simp only [Function.comp_apply,AngularTest.radius]
    linarith only [d,y,mul_le_mul_of_nonneg_right u.one (actual f false (z m)).le,
      actual f false (z m)]
  · intro i mi j mj p q
    exact w mi mj (Prod.ext p q)
  intro i _ j _ p _
  exact congrArg (normalAt f ∘ r) p

end
end Voronoi.AngularOrder
