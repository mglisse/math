import Voronoi.Lengths.Roles

/-!
# Verifying the length and width hypotheses at a mark
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

structure Residual (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (n : ℕ) (c J : ℝ) : Prop where
  rule : Rule n S
  group : Group S c J a t
  small : 100000000*c ≤ 1
  thin : ceiling 6*c ≤ 1
  bad : ∀ i ∈ S.M, ¬Soft.Large S threshold i
  fail : ∀ i ∈ S.M, ¬Tilted.Enough (sufficient n) S i

namespace Residual
variable (p : Residual S a t n c J)
include p

theorem routes : Tilted.Routes S a t := by
  refine ⟨p.group.toMeasurements,fun _ m => (p.rule _ m).1,?_⟩
  intro i mi
  obtain ⟨x,y,z,h⟩ := roles mi (p.rule _ mi).1 (p.bad _ mi)
  exact ⟨x,y,h.hit,h.short⟩

theorem range (mi : i ∈ S.M) : ∃ m, Range (a i) m := by
  refine Lengths.choose (p.group.pa _ mi) ?_
  have h : a i ≤ c := by linarith only [p.group.small _ mi,p.group.pa _ mi]
  exact (mul_le_mul_of_nonneg_left h (Powers.pos 6).le).trans p.thin

theorem visit (l : Roles S i x y z) : Stretch.Visit S a t i x z := by
  have mi := l.hit.mem
  have sz := (p.rule _ mi).1
  have g := p.group
  refine ⟨l.first,l.long sz,?_,?_,?_,g.pa _ mi,g.pt _ mi,g.size _ mi,
    g.near _ mi _ l.first.right _ l.first.left⟩
  · rw [← Tilted.measured g.toMeasurements mi]
    exact protect mi sz (smaller mi (p.bad _ mi)) l.first (l.long sz)
  · exact max_le ((g.band _ mi).2 _ l.first.left _ l.first.right)
      ((g.band _ mi).2 _ l.first.right _ l.first.left)
  linarith only [g.small _ mi,p.small]

theorem both (l : Roles S i x y z) (v₀ : Range (a i) m) :
    Rails.Both S a t i x y z (Tables.power (exponent n) m) := by
  have mi := l.hit.mem
  have g := p.group
  refine ⟨⟨l.hit,l.short,v₀.big n,g.pa _ mi,g.pt _ mi,g.size _ mi,
    v₀.lower (g.pa _ mi) n,shorter g.toMeasurements p.rule v₀ l.hit l.short,?_,
    thinner g.toMeasurements p.rule v₀ l.hit l.short (p.fail _ mi)⟩,p.visit l⟩
  linarith only [g.near _ mi _ l.hit.left _ l.hit.right,g.small _ mi,p.small]

theorem entry (l : Roles S i x y z) (v₀ : Range (a i) m) (cap : Stations.Caps S f) :
    ∃ o o', Beacons.Entry S a t i x y z (Tables.power (exponent n) m) f o o' := by
  have mi := l.hit.mem
  obtain ⟨o,sign⟩ := Midpoints.choose_sign p.group (by linarith only [p.small]) f mi l.hit.left
  obtain ⟨o',pred⟩ := Rungs.predict S i x y
  exact ⟨o,o',p.both l v₀,cap,sign,pred,l.eq,l.wide (p.rule _ mi).1⟩

end Residual

end
end Voronoi.Lengths
