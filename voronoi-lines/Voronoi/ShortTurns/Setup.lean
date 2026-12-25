import Voronoi.ShortTurns.Motion
import Voronoi.PoleRows.Setup

/-!
# Quantitative assumptions for resetting the core of a short chord
-/

namespace Voronoi.ShortTurns

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

/-- G is the required angular ratio and K is the ratio of key distances. -/
structure Setup (M c K G γ : ℝ) : Prop where
  size : Sizes M c K
  grow : 1 ≤ G
  later : 100000000*M*G ≤ K
  close : 100000000*M ≤ c*K
  pos : 0 < γ
  small : 1000000*γ ≤ c

theorem Setup.tiny (s : Setup M c K G γ) : γ ≤ 1 := by
  linarith only [s.small,s.size.tiny]

variable (d₀ : PoleRows.Region S M p) (com : Breadth.Common S c)
    (s : Setup M c K G γ) (w : Gaps S.M p T V E L K)

include d₀ com in
theorem input : Input S 2 c p := by
  refine ⟨by norm_num,?_,?_,com,d₀.net.near,d₀.net.gap⟩
  · intro i l
    linarith only [d₀.big,d₀.tall i l]
  intro i l x f
  linarith only [d₀.box i l x f]

def head (S : Sample R3 (some d)) (T : Rows S.label Z n) (e : Z) (j : Fin n) :=
  normal S (T.X j e) (T.l e).1

def angle (S : Sample R3 (some d)) (T : Rows S.label Z n) (e : Z) (j i : Fin n) :=
  ‖head S T e i-head S T e j‖

include d₀ w in
theorem distance (m : e ∈ E) (i : Fin n) :
    dist (head S T e i) (p (T.C e)) ≤ 12001*T.rad p e i := by
  have v := d₀.net.near _ (w.next m i) _ ((seen w.toMarked).outer _ m i).left
  have r : Travel.scale S 2 (T.X i e) ≤ 4000*T.rad p e i :=
    d₀.net.gap _ (w.next m i) _ (w.mem m) (w.pos _ m i)
  refine (dist_triangle _ (p (T.X i e)) _).trans ?_
  change dist (head S T e i) _ + T.rad p e i ≤ _
  change dist (head S T e i) (p (T.X i e)) ≤ _ at v
  linarith only [r,v]

end
end Voronoi.ShortTurns
