import Voronoi.Local.Tests

/-!
# Terminal bounds for roots and borrowers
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

def Roots (P : Angles) (c ε η J : ℝ) (S : Sample R3) :=
  ∃ B C₀, Layout S c ε η J B C₀ ∧
    ∀ I (h : I ⊆ S.M), OneBand I B.size → I.Nonempty →
      ∃ D T U, (∀ i ∈ I, B.size i = D) ∧
        Travel.Range (P.atQ (levels S.n)) (S.within I h) T D U

def Borrowers (c ε η J : ℝ) (S : Sample R3) := ∃ B C₀, Layout S c ε η J B C₀ ∧
  (∀ i ∈ S.M, B.size i ≤ B.diam i) ∧ (∀ i ∈ S.M, S.d i ≤ (η/100000)*B.size i)

theorem roots (V : Motion) (P : Angles) (p₀ : Setup c ε η J) (test : AngleTest (χ:=none) c n f)
    (slow : Slow f) : Guard.Bound (χ:=none) (Roots P c ε η J) := by
  obtain ⟨m₀,pack⟩ := Spatial.packing R3 3
  obtain ⟨M,u⟩ := spacing 2 p₀.pe
  obtain ⟨l,m,g,sl,travel⟩ := Travel.schedule V P
  refine Ribbon.spatial_radius R3 V (a:=steps V (choices m₀ n)) (b:=m) (m:=l) (R:=M)
    (price_slow V (pay_slow m₀ n slow)) sl ?_
  rintro S ⟨B,C₀,h,leaf⟩
  refine ⟨id,B.size,h.tasks V pack test u,?_⟩
  intro I sub O band fit
  rcases I.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim,
      fun _ l ne => (ne.mono l).ne_empty rfl |>.elim⟩
  obtain ⟨D,T,U,eq,r⟩ := leaf I sub band ne
  refine Travel.Range.cover P (S.within I sub) r travel (O:=O) ?_
  intro j mj x hx
  rw [← eq _ mj]
  exact fit _ mj _ hx

theorem borrowers (V : Motion) (p₀ : Setup c ε η J) (test : AngleTest (χ:=none) c (n+1) f)
    (slow : Slow f) : Guard.Bound (χ:=none) (Borrowers c ε η J) := by
  obtain ⟨m₀,pack⟩ := Spatial.packing R3 3
  obtain ⟨M,u⟩ := spacing 2 p₀.pe
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine p₀)
  refine Ribbon.spatial_radius R3 V (a:=steps V (choices m₀ (n+1))) (b:=count n+1) (m:=l) (R:=M)
    (price_slow V (pay_slow m₀ (n+1) slow)) (loss_slow n slow).density ?_
  rintro S ⟨B,C₀,h,below,short⟩
  refine ⟨id,B.size,h.tasks V pack test u,?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) B.size id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I a O D p₁ l near
  exact ((h.sub sub).plan _ a (.inr ⟨D,p₁,l⟩)).translated (O:=O) test (fun _ m => below _ (sub (a m))) l near

end
end Voronoi.Local
