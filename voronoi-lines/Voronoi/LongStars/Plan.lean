import Voronoi.LongStars.Count

/-!
# A sufficiently narrow frame supplies both comparisons
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}
variable {p : Setup d c R ε}
variable {a₀ t₁ : Finset S.label → ℝ}

structure Settings (p : Setup d c R ε) (B A K D ξ : ℝ) : Prop where
  boost : PinnedRadii.Boost c B A K R D 1000000
  pos : 0 < ε
  small : ε ≤ c^2/10000
  thin : 1000000000*ξ ≤ 1
  cap : ξ ≤ p.δ
  bound : 20*B*ξ ≤ c
  narrow : 402*ξ ≤ c/2

namespace Settings
variable (s : Settings p B A K D ξ) (g₀ : Paths.Group S ξ 0 a₀ t₁)
include s g₀

theorem limits : Chords.Limits c 1 B S := by
  refine ⟨?_,?_,?_⟩
  · intro i m
    have r := S.positive_r _ m
    linarith only [g₀.short m,r,mul_le_mul_of_nonneg_right (g₀.small _ m) r.le,
      mul_le_mul_of_nonneg_right s.thin r.le]
  · intro i x y e
    exact (mul_le_mul_of_nonneg_left (g₀.dir _ e.mem _ e.right _ e.mem _ e.left)
      (mul_pos (by norm_num) s.boost.pb).le).trans s.bound
  intro i x y e
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (g₀.dir _ e.mem _ e.right _ e.mem _ e.left)
    (by norm_num : (0:ℝ) ≤ 402)).trans s.narrow

theorem inputs : StarInputs.Setup S c B A K R D ε :=
  ⟨s.boost,s.pos,s.small,s.limits g₀,
    fun _ m _ b _ n _ l => (g₀.cap _ m _ b _ n _ l).trans (by linarith only [s.thin])⟩

theorem bound_pairs (keys : StarInputs.Keys S name K) (e : Eligible S c B ε P₀)
    (h L : ℕ) :
    NamedPrice.ForPairs S name P₀ p.gap h L p.rows (p.cost L) := by
  obtain ⟨_,_,a⟩ := StarTurns.plan g₀ s.cap s.thin
  exact long (p:=p) (s.inputs g₀) keys a e h L

end Settings

end
end Voronoi.LongStars
