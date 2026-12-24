import Voronoi.Travel.Schedule

/-!
# The position order at a fixed length
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

theorem Range.patch (v : Range p S T D U)
    (close : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ 2*D) :
    Patch p (S.inUnits O one_pos) T D U := by
  let Y := S.inUnits O one_pos
  have r (i) : Y.r i = S.r i := div_one _
  have s (i) : Y.d i = S.d i := div_one _
  have g (i) : Guard.band Y i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Patch p Y T D U
  refine ⟨⟨v.strides.shift O,⟨v.cap.unit,v.cap.near⟩,v.pos,v.cost,?_,?_,?_⟩,?_⟩
  · intro i m
    rw [s]
    exact v.short _ m
  · intro i m j l
    rw [r,r,g,g]
    exact v.bands _ m _ l
  · intro i m x h j l y k
    rw [Guard.normal_shift,Guard.normal_shift]
    exact v.common _ m _ h _ l _ k
  intro i m x h
  rw [Bundle.translated_foot,← dist_eq_norm]
  linarith only [close _ m _ h,v.pos]

/-- Recenter an ordinary spatial group to apply the schedule. Its
radius bands and the sets of labels do not change under translation. -/
theorem Range.cover (P : Angles χ) (Y : Sample R3 χ)
    (v : Range (P.atQ (levels Y.n)) Y T D U)
    (d : ∀ (S : Sample R3 χ) T D U, Patch (P.atQ (levels S.n)) S T D U →
      Ribbon.Cover (fun Z => Ribbon.Schedule Z b₁ (f (levels S.n))) m S)
    (fit : ∀ i ∈ Y.M, ∀ x ∈ i, dist (Y.Q i x) O ≤ 2*D) :
    Ribbon.Cover (fun Z => Ribbon.Schedule Z b₁ (f (levels Y.n))) m Y := by
  obtain ⟨c,l,w⟩ := d (Y.inUnits O one_pos) T D U (v.patch fit)
  refine ⟨c,l,?_⟩
  intro F h ne col
  obtain ⟨r,k,lim⟩ := w F h ne col
  have e (i) : Guard.band (Y.inUnits O one_pos) i = Guard.band Y i :=
    congrArg Dyadic.idx (div_one (Y.r i))
  refine ⟨r,?_,lim⟩
  intro i m j n a
  exact (e i).symm.trans ((k _ m _ n a).trans (e j))

theorem outer_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D U, Range (P.atQ (levels S.n)) S T D U) (Agreement.Bound j₀) := by
  obtain ⟨m,b,g,sl,d⟩ := schedule_at V P pv pz
  refine Ribbon.spatial_at R3 V pv (a:=2) (b:=b) (m:=m) (R:=2) (Agreement.Bound.const 1) sl ?_
  rintro S ⟨T,D,U,v⟩
  have gauge : Gauge S id (fun _ => D) :=
    ⟨fun _ _ => v.pos,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.short _ h)⟩
  refine ⟨id,fun _ => D,⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro _ _ _ _ _ _ _ A
    obtain ⟨i,u⟩ := A.full 0
    obtain ⟨j,l⟩ := A.full 1
    have e : 2*D < D := A.gaps (by decide : (0 : Fin 2) < 1) i u j l
    exact False.elim (by linarith only [v.pos,e])
  intro I sub O _ fit
  exact Range.cover P _ (v.sub sub) d (O:=O) fit

theorem outer (V : Motion χ) (P : Angles χ) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D U, Range (P.atQ (levels S.n)) S T D U) := 
  (outer_at V P (V.slow _).iterated P.slow.iterated).classical_rate

end
end Voronoi.Travel
