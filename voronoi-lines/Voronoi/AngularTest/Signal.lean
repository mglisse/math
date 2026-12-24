import Voronoi.AngularTest.Reading

/-!
# Passing a reading to the joint angle and cylinder estimate
-/

namespace Voronoi.AngularTest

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
variable {u : Test p}

theorem Reading.signal (w : Reading u S O N H i x y) (t : ‖N‖ = 1)
    (l : tilt S N i x ∈ Set.Icc A B) :
    ∃ b, CylinderTest.Signal (S.inUnits O one_pos) u.gauge (p.angles.atQ 0).δ H N
      (A/10) (4*B) x y b := by
  rcases w.valid with v|⟨a,r,c⟩
  · obtain ⟨d,y₁,y₂⟩ := feet u w.hit w.positive w.cap v t
    exact ⟨0,i,d,by linarith only [l.1,y₁],by linarith only [l.2,y₂]⟩
  have b : S.r i * tilt S N i x > 0 := mul_pos (S.positive_r _ w.hit.mem) w.positive
  have h := mul_pos (b.trans_le r) (length_pos w.hit)
  have f : H*length S i x y ≤ u.gauge.ε/64*(S.r i * tilt S N i x)^2 := by
    linarith only [mul_le_mul_of_nonneg_right u.space h.le,
      mul_le_mul_of_nonneg_left c u.gauge.pos.le,h]
  refine ⟨1,i,⟨w.hit.mem,w.hit.left,w.hit.right,w.hit.ne⟩,?_⟩
  dsimp only
  rw [Guard.normal_shift,show ‖normal S i x-N‖ = tilt S N i x from (dist_eq_norm ..).symm,
    show (S.inUnits O one_pos).r i = S.r i from div_one _,sub_zero,Sample.shift,
    Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact ⟨⟨by linarith only [l.1,w.positive],le_min (by linarith only [l.2,w.positive])
    (by linarith only [u.cap,w.cap])⟩,r,a,f⟩

theorem graph (u : Test p) (t : ‖N‖ = 1)
    (Y : Fin u.rows → E₀ → Finset S.label)
    (d : ∀ i (a : E₀), Reading u S O N H (Y i a) a.val.1 a.val.2)
    (g : ∀ i j, i < j → ∀ a b,
      u.A * tilt S N (Y i a) a.val.1 < tilt S N (Y j b) b.val.1) :
    Timeline.Cheap E₀ (density (u.rate (levels S.n))) := by
  rcases E₀.eq_empty_or_nonempty with z|l
  · exact Horizon.empty z _
  letI : Nonempty ↥E₀ := Finset.nonempty_coe_sort.mpr l
  obtain ⟨lo,hi,x,y,q,v⟩ := Rings.layers
    (g:=fun i a => tilt S N (Y i a) a.val.1) (fun i a => (d i a).positive) g
  apply Horizon.pay
  refine Copies.Price.sparse (CylinderTest.signals (p₀:=p.angles.atQ (levels S.n))
    (S:=S.inUnits O one_pos) (H:=H) (F:=Horizon.edges E₀)
    (l₁:=fun i => lo i/10) (z₁:=fun i => 4*hi i) u.net rfl t
    (p.angles.bound (levels S.n) _) rfl (fun i => div_pos (x i) (by norm_num)) ?_ ?_ ?_ ?_)
    S.rank_size
  · intro i
    linarith only [x i,y i]
  · intro i j k
    have z : 100*(p.angles.atQ (levels S.n)).K ≤ u.A := u.angle
    linarith only [q k,mul_le_mul_of_nonneg_right z ((x i).trans_le (y i)).le,x j]
  · intro i j k
    linarith only [q k,mul_le_mul_of_nonneg_right u.cylinder ((x i).trans_le (y i)).le,x j]
  intro a b l i
  exact (d i ⟨(a,b),l⟩).signal t (v i _)

end
end Voronoi.AngularTest
