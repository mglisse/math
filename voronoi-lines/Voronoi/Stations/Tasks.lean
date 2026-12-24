import Voronoi.Stations.Orders

/-!
# Combining the spatial test with the two terminal tests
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

namespace Plan
variable (p₀ : Plan S c ε η J B)
include p₀

theorem tasks (V : Motion χ) (test : AngleTest (χ:=χ) c n f) (g₀ : Spacing 2 ε M) :
    Tasks S id B.size (fun _ => True) (levels S.n) (steps V (needed n))
      (price V (outer n f)) M := by
  have gauge : Gauge S id B.size :=
    ⟨fun _ h => p₀.ps h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p₀.report _ h)⟩
  refine ⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩
  intro i _ x _ I sub fit A
  refine ((p₀.shift (S.Q i x)).sub sub).blocks V _ test g₀ ?_ A
  intro j hj y hy
  change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

theorem translated (test : AngleTest (χ:=χ) c (m+1) f)
    (below : ∀ i ∈ S.M, B.size i ≤ B.diam i)
    (band : ∀ i ∈ S.M, B.size i ∈ Set.Icc D (2*D))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ (ε/100000)*D) :
    Ribbon.Schedule S (count m+1) (Orders.density (loss m f (levels S.n))) := by
  obtain ⟨z,g,l⟩ := (p₀.shift O).radius test below band
    (fun i a x k => by rw [Bundle.translated_foot,← dist_eq_norm]; exact size _ a _ k)
  have e (i) : Guard.band (S.inUnits O one_pos) i = Guard.band S i :=
    congrArg Dyadic.idx (div_one (S.r i))
  refine ⟨z,?_,l⟩
  intro i v j a k
  exact (e i).symm.trans ((g i v j a k).trans (e j))

end Plan

def Roots (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ B, Plan S c ε η J B ∧
    ∀ I (h : I ⊆ S.M), OneBand I B.size → I.Nonempty →
      ∃ D T U, (∀ i ∈ I, B.size i = D) ∧
        Travel.Range (P.atQ (levels S.n)) (S.within I h) T D U

def Borrowers (c ε η J : ℝ) (S : Sample R3 χ) := ∃ B, Plan S c ε η J B ∧
  (∀ i ∈ S.M, B.size i ≤ B.diam i) ∧ (∀ i ∈ S.M, S.d i ≤ (η/100000)*B.size i)

theorem loss_at {j₀ : ℕ} (m : ℕ) (s : Agreement.Bound j₀ f) :
    Agreement.Bound j₀ (loss m f) :=
  (Agreement.Bound.const _).mul ((Agreement.Bound.const 16).mul s)

theorem outer_at {j₀ : ℕ} (m : ℕ) (s : Agreement.Bound j₀ f) :
    Agreement.Bound j₀ (outer m f) :=
  loss_at _ ((Agreement.Bound.const _).mul ((Agreement.Bound.const _).add s))

theorem roots {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (p₀ : Setup c ε η J) (test : AngleTest (χ:=χ) c n f)
    (slow : Agreement.Bound j₀ f) : Guard.Bound (χ:=χ) (Roots P c ε η J) (Agreement.Bound j₀) := by
  obtain ⟨M,u⟩ := spacing 2 p₀.pe
  obtain ⟨l,m,g,sl,travel⟩ := Travel.schedule_at V P pv pz
  refine Ribbon.spatial_at R3 V pv (a:=steps V (needed n)) (b:=m) (m:=l) (R:=M)
    (price_at V pv (outer_at n slow)) sl ?_
  rintro S ⟨B,h,leaf⟩
  refine ⟨id,B.size,h.tasks V test u,?_⟩
  intro I sub O band fit
  rcases I.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim,
      fun _ l ne => (ne.mono l).ne_empty rfl |>.elim⟩
  obtain ⟨D,T,U,eq,r⟩ := leaf I sub band ne
  refine Travel.Range.cover P (S.within I sub) r travel (O:=O) ?_
  intro j mj x hx
  rw [← eq _ mj]
  exact fit _ mj _ hx

theorem borrowers {j₀ : ℕ} (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (p₀ : Setup c ε η J) (test : AngleTest (χ:=χ) c (n+1) f)
    (slow : Agreement.Bound j₀ f) : Guard.Bound (χ:=χ) (Borrowers c ε η J) (Agreement.Bound j₀) := by
  obtain ⟨M,u⟩ := spacing 2 p₀.pe
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine p₀)
  refine Ribbon.spatial_at R3 V pv (a:=steps V (needed (n+1))) (b:=count n+1) (m:=l) (R:=M)
    (price_at V pv (outer_at (n+1) slow)) (OneBand.density (loss_at n slow)) ?_
  rintro S ⟨B,h,below,short⟩
  refine ⟨id,B.size,h.tasks V test u,?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) B.size id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I a O D _ l near
  exact ((h.sub sub).sub a).translated (O:=O) test (fun _ m => below _ (sub (a m))) l near

end
end Voronoi.Stations
