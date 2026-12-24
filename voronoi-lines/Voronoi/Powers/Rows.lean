import Voronoi.Powers.Return

/-!
# The observation before each retained step
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open Stations
variable {B₀ : Stations.Data S.label} {I : Finset (Finset S.label)} {f : ℕ → ℕ}
variable {u₀ v₀ : Bool} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {A₁ : Fin (Rising.twice l₀+1) → S.label → S.label → Finset S.label}

def Spaced (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ)
    (F : S.label → S.label → Prop) (A : Fin n → S.label → S.label → Finset S.label) :=
  ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y u v⦄, F x y → F u v →
    D₁ (A r x y) ≤ L₁ (A r' u v) u v

structure Rows (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ)
    (B : Stations.Data S.label) (ε s : ℝ) (F : S.label → S.label → Prop)
    (A : Fin (Rising.twice l₀+1) → S.label → S.label → Finset S.label)
    (u₀ v₀ : Bool) : Prop extends Records S B ε s F A u₀ v₀ where
  growth : Spaced S D₁ L₁ F A

namespace Rows

variable (d₀ : Rows S D₁ L₁ B₀ ε s F A₁ u₀ v₀)
variable (p : Ready S D₁ L₁ c ε η J a t B₀)
variable {r r' : Fin (l₀+1)}
include d₀ p

theorem far (h : F x y) (r) : Stations.Far S s (A₁ (Rising.keep r) x y) x y :=
  (p.remote (d₀.pin _ h) (d₀.pin _ h) (d₀.growth (Rising.earlier r) h h)).1

theorem gaps (lt : r < r') (h : F x y) (l : F u v) :
    10*|Stations.pos S (A₁ (Rising.keep r) x y) y| <
      |Stations.pos S (A₁ (Rising.keep r') u v) v| := by
  have b := d₀.growth (Rising.between lt) h l
  have g := (p.remote (d₀.pin _ l) (d₀.pin _ l) (d₀.growth (Rising.earlier r') l l)).2
  have z := (d₀.pin (Rising.keep r) h).hit.mem
  linarith only [b,g,p.limits.high z,
    p.limits.short (d₀.pin (Rising.before r') l).hit,
    diameter_le p.measured z,S.positive_d _ z,(d₀.far p h r).short]

theorem move (lt : r < r') (h : F x y) (l : F x z) :
    Move S (Angular.axes B₀.frame u₀) (t (A₁ (Rising.keep r) x y))
      (A₁ (Rising.keep r) x y) x (A₁ (Rising.keep r') x z) x :=
  p.across (d₀.pin _ l) (d₀.pin _ l) (d₀.growth (Rising.earlier r') l l)
    (d₀.pin _ h) (d₀.growth (Rising.between lt) h l) (d₀.first _ h) (d₀.first _ l)

theorem advance (lt : r < r') (h : F x y) (l : F x z) :
    Advance S (Angular.axes B₀.frame u₀)
      (A₁ (Rising.keep r) x y) x y (A₁ (Rising.keep r') x z) := by
  have g := d₀.move p lt h l
  have mi := (d₀.pin (Rising.keep r) h).hit.mem
  have a₀ := p.board.thin _ mi
  rw [p.length] at a₀
  exact ⟨g.turn,by linarith only [g.margin,(d₀.far p h r).short,a₀,S.positive_d _ mi]⟩

theorem local_order (sel : Fin n ↪o Fin (l₀+1)) (sub : ∀ ⦃x y⦄, G x y → F x y) :
    First S (Angular.axes B₀.frame u₀) c (ε/100000) (η/100000) J s
      B₀.size G (fun i => A₁ (Rising.keep (sel i))) := by
  obtain ⟨side,e⟩ := d₀.sides
  refine ⟨Scales.fine p.board.setup,p.board.aligned,p.board.cap,p.board.report,
    ⟨side,fun _ _ h => e (sub h)⟩,fun _ _ _ l => d₀.pin _ (sub l),?_,?_⟩
  · intro r r' lt x y h
    have d := (Rising.between (sel.strictMono lt)).trans (Rising.earlier _)
    exact p.radius (d₀.pin _ (sub h)) (d₀.pin _ (sub h)) (d₀.growth d (sub h) (sub h))
      (d₀.first _ (sub h)) (d₀.first _ (sub h))
  intro r r' lt x y z h l
  have mi := (d₀.pin (Rising.keep (sel r)) (sub h)).hit.mem
  have b := p.board.fit _ mi
  rw [p.length] at b
  exact (d₀.move p (sel.strictMono lt) (sub h) (sub l)).ordered mi
    (p.measured.pt _ mi) p.board.setup.tiny p.board.setup.pos b

end Rows

end
end Voronoi.Powers
