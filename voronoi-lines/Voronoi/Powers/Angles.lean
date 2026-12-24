import Voronoi.Powers.Rows

/-!
# Ordering stations on the second line of each tested pair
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
variable {e : Bool}

abbrev many (n : ℕ) := Fintype.card Bool * (n*9)
def rate (n : ℕ) (f : ℕ → ℕ) := fun h =>
  (Fintype.card Bool)^(many n+1)*charge n f h

theorem rate_slow (n : ℕ) (s : Slow f) : Slow (rate n f) :=
  (Slow.const _).mul (charge_slow n s)

def positive (S : Sample R3 χ) (A : Fin n → S.label → S.label → Finset S.label)
    (e : Bool) (r : Fin n) (x y : S.label) :=
  decide (0 ≤ Stations.pos S (A r x y) y) = e

theorem Rows.test (p : Ready S D₁ L₁ c ε η J a t B₀)
    (d₀ : Rows S D₁ L₁ B₀ ε s F A₁ u₀ v₀)
    (u : AngleTest (χ:=χ) c n f)
    (sel : Fin (n*9+1) ↪o Fin (l₀+1)) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (sign : ∀ ⦃x y⦄, G x y → ∀ r, positive S A₁ e (Rising.keep (sel r)) x y)
    (q : ℕ) : Sparse univ G q (charge n f (levels S.n)) := by
  let A := fun r => A₁ (Rising.keep (sel r))
  let L := fun r => {T | ∃ x y, G x y ∧ T = Stations.pos S (A r x y) y}
  have o ⦃r r'⦄ (v : r < r') : Stations.Ordered (L r) (L r') := by
    refine Stations.ordered (u₀:=e) _ _ ?_ ?_
    · rintro _ ⟨x,y,a,rfl⟩ _ ⟨z,w,b,rfl⟩
      exact d₀.gaps p (sel.strictMono v) (sub a) (sub b)
    rintro _ ⟨x,y,a,rfl⟩
    exact sign a _
  let b := Angular.axes B₀.frame u₀
  let w : Stations.Series S b s G (n*9+1) :=
    ⟨A,L,o,fun _ _ _ l => d₀.far p (sub l) _,fun _ x y h => ⟨x,y,h,rfl⟩,
      fun _ _ lt _ _ _ h l => d₀.advance p (sel.strictMono lt) (sub h) (sub l)⟩
  exact w.angular (axes_caps p.board.caps _) (d₀.local_order p sel sub) u q

theorem angles {A₁ : Fin (Rising.twice (many n)+1) → S.label → S.label → Finset S.label}
    (p : Ready S D₁ L₁ c ε η J a t B₀)
    (d₀ : Rows S D₁ L₁ B₀ ε s F A₁ u₀ v₀)
    (u : AngleTest (χ:=χ) c n f) (q : ℕ) :
    Sparse univ F q (rate n f (levels S.n)) := by
  refine Sparse.steps (fun e r => positive S A₁ e (Rising.keep r))
    (Nat.lt_succ_self (many n)) (fun _ _ _ _ => ⟨_,rfl⟩) ?_
  intro e sel
  exact d₀.test (e:=e) p u sel (fun _ _ h => h.1) (fun _ _ h => h.2) q

abbrev trials (n : ℕ) := Stations.count (Rising.twice (many n))

def fee (n : ℕ) (f : ℕ → ℕ) := Stations.loss (Rising.twice (many n)) (rate n f)

theorem fee_slow (n : ℕ) (s : Slow f) : Slow (fee n f) :=
  Stations.loss_slow _ (rate_slow n s)

theorem pinned (p : Ready S D₁ L₁ c ε η J a t B₀)
    (u : AngleTest (χ:=χ) c n f) (q : ℕ)
    (A : Chords.Table S (trials n+1)) (growth : Spaced S D₁ L₁ F A)
    (full : ∀ x y, F x y → ∀ r, ∃ z, PinAt S B₀ ε s (A r x y) x y z) :
    Sparse univ F q (fee n f (levels S.n)) := by
  let U := fun r i x y => ∃ a b, F a b ∧ i = A r a b ∧ L₁ i a b = L₁ i x y
  refine Stations.extract_if (m:=Rising.twice (many n)) (f:=rate n f) (S:=S) (B:=B₀)
    (ε:=ε) (s:=s) U ?_ ?_ ?_
  · rintro r i x y ⟨a,b,h,l,w⟩
    exact ⟨a,b,h,l,w.trans (p.limits.symm i x y)⟩
  · exact fun x y h r => ⟨_,⟨x,y,h,rfl,rfl⟩,full x y h r⟩
  intro o G A' u₀ v₀ d col
  refine angles p ⟨d,?_⟩ u q
  intro r r' lt x y z w g h
  obtain ⟨a,b,k,m,_⟩ := col r g
  obtain ⟨a',b',k',m',w'⟩ := col r' h
  rw [← w',m,m']
  exact growth (o.strictMono lt) k k'

end
end Voronoi.Powers
