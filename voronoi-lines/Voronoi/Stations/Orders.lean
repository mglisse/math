import Voronoi.Stations.Extract

/-!
# The spatial order and the internal radius order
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

abbrev span (n : ℕ) := (n*9+1)*(n+1)
abbrev needed (n : ℕ) := count (span n)
def outer (n : ℕ) (f : ℕ → ℕ) := loss (span n) (fee n f)

theorem outer_slow (n : ℕ) (s : Slow f) : Slow (outer n f) := loss_slow _ (fee_slow n s)

namespace Plan
variable (p₀ : Plan S c ε η J B)
include p₀

theorem blocks (V : Motion χ) (q : ℕ) (test : AngleTest (χ:=χ) c n f)
    (u : Spacing 2 ε M) (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*B.size i)
    (A₁ : Nearest.Series S B.size (steps V (needed n)) M) :
    Sparse univ A₁.record q (price V (outer n f) (levels S.n)) := by
  have t := Scales.fine p₀.setup
  refine breakup V q t.pe (t.ec.trans t.cap) u.big u.jump (fun _ m => p₀.ps m) size
    (PinAt S B ε) ?_ ?_ A₁
  · intro s i x y z k hit hz h small earlier low
    have r := p₀.ps earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro u v
    exact ((S.L u).sizes (S.X k)).1.trans
      (by change ‖S.Q k u‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of v),low,r])
  intro s U F sub gap cover
  refine extract (m:=span n) (f:=fee n f) U cover ?_
  intro r G A u₀ v₀ d col
  refine d.outer p₀ ?_ test q
  intro i j lt x y z v e h
  exact (mul_le_mul_of_nonneg_right u.high (p₀.ps (d.pin i e).hit.mem).le).trans
    (gap (r.strictMono lt) _ (col _ e) _ (col _ h)).le

/-- At the end of the spatial order for borrowers, both contacts fit
in one small ball. Radius breaks the remaining ties. -/
theorem radius (test : AngleTest (χ:=χ) c (m+1) f)
    (below : ∀ i ∈ S.M, B.size i ≤ B.diam i)
    (band : ∀ i ∈ S.M, B.size i ∈ Set.Icc D (2*D))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ (ε/100000)*D) :
    Ribbon.Schedule S (count m+1) (Orders.density (loss m f (levels S.n))) := by
  let r := Timeline.index (S.M.image (Guard.band S)) ∘ Guard.band S
  let g := Timeline.index_strict (S.M.image (Guard.band S))
  refine ⟨r,fun _ l _ a => g.injOn (mem_image_of_mem _ l) (mem_image_of_mem _ a),
    Orders.scalar S.rank_size ?_⟩
  intro v
  let U := fun k => S.M.filter fun i => r i ∈ v.piece k
  refine extract (m:=m) (f:=f) (B:=B) (ε:=ε) (s:=(ε/100000)*D) U ?_ ?_
  · intro x y g k
    obtain ⟨i,l,a⟩ := g k
    have hit : S.Hit i x y := Sample.hit l
    have mi := hit.mem
    refine ⟨i,mem_filter.mpr ⟨mi,a⟩,x,hit,.inl rfl,size _ mi _ hit.left,?_,
      mul_le_mul_of_nonneg_left (band _ mi).1 (Scales.fine p₀.setup).pe.le⟩
    intro z hz
    exact ((S.L z).sizes (S.X i)).1.trans (size _ mi _ (hit.mem_of hz))
  intro o G A u₀ v₀ h col
  have small (i) (mi : i ∈ S.M) : 1000000*(ε/100000*D) ≤ B.diam i := by
    have d := p₀.ps mi
    have l := mul_le_mul_of_nonneg_left (band _ mi).1 p₀.setup.pe.le
    linarith only [l,below _ mi,d,mul_le_mul_of_nonneg_right
      (show ε ≤ 1/100 from by linarith only [p₀.setup.ec,p₀.setup.tiny]) d.le]
  have z : Rows S B ε J (ε/100000*D) G A u₀ v₀ := by
    refine ⟨h,fun _ _ _ a => small _ (h.pin _ a).hit.mem,?_⟩
    intro i j lt x y z l e a
    obtain ⟨mi,t⟩ := mem_filter.mp (col i e)
    obtain ⟨mj,u⟩ := mem_filter.mp (col j a)
    exact .inr (p₀.bands _ mi _ mj ((g.lt_iff_lt (mem_image_of_mem _ mi)
      (mem_image_of_mem _ mj)).mp (v.apart (o.strictMono lt) _ t _ u)))
  exact z.both p₀.toBoard le_rfl (fun _ _ _ a => size _ (h.pin _ a).hit.mem _ (h.pin _ a).hit.right)
    (fun _ _ _ a => small _ (h.pin _ a).hit.mem) test _

end Plan

end
end Voronoi.Stations
