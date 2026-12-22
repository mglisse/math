import Voronoi.ContactOrder.Retag

/-!
# Retaining simultaneous pair witnesses after the exceptional centers
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open Local
open Exposure Filter
open scoped Topology
variable {Z : Layout S} {safe : Safety S}

def Ready (r : Retag F f o G) (P : ListData S b K) (k : Fin b) :=
  ∀ i, Available S (P.next (r.src i) k) (G.x i) (G.y i) (labels G)

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem fits (wide : 8 ≤ K) : P.A.Fits 1 (2*P.D f) :=
  ⟨one_pos,le_rfl,by simpa using wide,fun k =>
    mul_le_mul_of_nonneg_left ((u.long _ u.root k).trans
      (mul_le_of_le_one_left (u.positive u.root).le u.small)) (by norm_num)⟩

theorem band_mem (l : Link P H f e) (k) :
    ‖Height.h g.N (P.X e k-P.Y f)‖ ∈ P.A.interval k := by
  have v := (abs_norm_sub_norm_le _ _).trans (u.displacement l k).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),g.normT,mul_one] at v
  have t := mul_le_mul_of_nonneg_right u.tiny (norm_nonneg (P.V e k c))
  obtain ⟨a,b⟩ := u.length _ l.mem k c
  constructor <;> linarith only [a,b,(abs_le.mp v).1,(abs_le.mp v).2,t,norm_nonneg (P.V e k c)]

theorem pick_rows (r : Retag F f o G) (l : ∀ e ∈ F, Link P H f e)
    (wide : 8 ≤ K) (many : m+loss d₀ (Exposure.cap 0) ≤ b) :
    ∃ t : Fin m ↪o Fin b, ∀ k, Ready r P (t k) := by
  let band (k : Fin b) (W) := ‖Height.h g.N (S.X W-P.Y f)‖ ∈ P.A.interval k
  have no : ∀ ⦃k j W⦄, band k W → band j W → k = j := by
    intro k j W a b
    by_contra n
    exact Set.disjoint_left.mp ((u.fits wide).candidates.disj k (mem_univ _) j (mem_univ _) n) a b
  refine suborder (Reach.Usually.imp (Exposure.clear no (labels_size G)) ?_) many
  intro k a i
  have s := l _ (r.mem i)
  exact on_edge G i a (u.band_mem s k) (r.hit (u.outer _ s.mem k))

end Scene

end
end Voronoi.ContactOrder
