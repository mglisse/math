import Voronoi.Interleave.Guard
import Voronoi.WalkTest

/-!
# Selecting common signs and references on enough layers
-/

namespace Voronoi.Interleave

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {how : WalkTest.Method}
variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Scene β h}
variable {X : ι → Scene β h} {U W : Finset ι} {R : Bool → α → α} {N : ℕ}


variable [Fintype ι]

def Good (X : ι → Scene β h) (V : Bool → α → β) (E : Finset α) (k : ℕ) :=
  ∀ ⦃e f⦄, e ∈ E → f ∈ E →
  Usually k (fun i => (X i).check (V false e) (V true e) (V false f) (V true f))

def loss (k N : ℕ) := (3*N)*(3*N*k)

theorem protect (g : Good X V E k) (s : SimplePair (V false) (V true) E)
    (up : ∀ i, Up (X i) (V false) (V true) E)
    (p : Later V E F U (refs X V) R)
    (color : ∀ e ∈ F, ∀ i ∈ U, tint X V R e i = τ) :
    Safe V F U (heights X V) N (loss k N) H (2^h) := by
  intro S sub size W small many
  have cap := (expanded_size R S).trans (Nat.mul_le_mul_left 3 size)
  have l := p.contains sub
  have t := Usually.all cap (fun _ m => Usually.all cap (fun _ n => g (l m) (l n)))
  obtain ⟨i,u,v⟩ := t.meet many
  exact ⟨i,u,clear (prepare (up _) s p (fun e a => color _ a _ (small u)) (small u) sub v)
    (restricted s (sub.trans p.sub)) H⟩

def layers (how : WalkTest.Method) (k r : ℕ) := (36*36)*(2*WalkTest.layers how (loss k (WalkTest.size how r)) r + 1)

def price (how : WalkTest.Method) (b r h : ℕ) := 2^b * Fintype.card Bool * WalkTest.cost how b r (2^h)

def total (how : WalkTest.Method) (b r h : ℕ) := expand b (expand b (price how b r h))

def cost (how : WalkTest.Method) (b r h : ℕ) := 2 * total how b r h

theorem enough (s : layers how k r ≤ b) (p : b ≤ (36*36)*n) :
    Fintype.card Bool * WalkTest.layers how (loss k (WalkTest.size how r)) r < n := by
  rw [Fintype.card_bool]
  unfold layers at s
  omega

theorem select (g : Good X V E k) (s : SimplePair (V false) (V true) E)
    (up : ∀ i, Up (X i) (V false) (V true) E)
    (big : layers how k r ≤ Fintype.card ι) :
    ThinAt V E (total how (Fintype.card ι) r h) := by
  refine Compression.references (W:=univ) (wins (heights X V)) ?_
  intro F U _ l _ R _ p
  rw [card_univ] at l
  refine one_color (tint X V R) (enough big l) ?_
  intro S sz W wu many τ w
  exact WalkTest.count (protect g s up (p.subgraph sz wu) w) many

theorem orient (g : Good X V E k) (s : SimplePair (V false) (V true) E)
    (up : ∀ i, Up (X i) (V false) (V true) E)
    (big : layers how k r ≤ Fintype.card ι) :
    Charged E (V false) (V true) (cost how (Fintype.card ι) r h) :=
  peel fun _ sub => select (X:=X) (V:=V) (k:=k)
    (fun _ _ m n => g (sub m) (sub n)) (restricted s sub)
    (fun i _ m => up i (sub m)) big

end
end Voronoi.Interleave
