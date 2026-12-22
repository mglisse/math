import Voronoi.ContactOrder.Street

/-!
# Starting at the first successful row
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
variable {f : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open NearFoot
open Exposure Filter
open scoped Topology
variable {τ : ℝ}
variable {v : Street P H F L η c f o g G ξ ω τ ρ ζ}

/-- Only use the small graph in the strict comparisons. The
original scene supplies its coordinates, lengths and reference feet. -/
structure Display (v : Street P H F L η c f o g G ξ ω τ ρ ζ) (m : ℕ) where
  t : Fin (m+1) ↪o Fin b
  ready : ∀ i, Ready v.toRetag P (t i)
  large : 8 ≤ K
  Z : Layout S
  good : Good Z (fun _ _ _ _ _ => True)
  tweak : Tweak Z P f g η (2*ρ)
  direction : ∀ i, ‖(Z.1 i).u-(S.L i).u‖ ≤ ρ/2*P.D f

theorem Street.display (v : Street P H F L η c f o g G ξ ω τ ρ ζ)
    (wide : 8 ≤ K) (many : m+1+loss d₀ (Exposure.cap 0) ≤ b) :
    Nonempty (Display v m) := by
  obtain ⟨t,p⟩ := v.scene.pick_rows v.toRetag v.links wide many
  have w : ∀ᶠ Z in 𝓝 (start S), ∀ i, ‖(Z.1 i).u-(S.L i).u‖ ≤ ρ/2*P.D f :=
    eventually_all.mpr fun i => near_at (b:=start S) (F:=fun Z : Layout S => (Z.1 i).u)
      (by fun_prop) (mul_pos (half_pos v.acc.pr) v.pd)
  obtain ⟨Z,⟨a,d⟩,good⟩ := realize ((v.scene.tweak (mul_pos (by norm_num : (0:ℝ) < 2)
    v.acc.pr)).and w)
  exact ⟨t,p,wide,Z,good,a,d⟩

namespace Display
variable (a : Display v m)

abbrev graph := translateGraph (a.good.move G) (P.Q f o)

abbrev A := suffix P.A (by linarith only [a.large] : 0 < K) a.t

abbrev query (k : Fin (m+1)) (i : G.edge) :=
  Exposure.point a.Z G (P.next (v.src i) (a.t k)) i

abbrev len (k : Fin (m+1)) (i : G.edge) := ‖P.V (v.src i) (a.t k) c‖

theorem length (k i) : a.len k i ∈ Set.Icc (P.A.lo (a.t k)) (P.A.hi (a.t k)) :=
  v.scene.length _ (v.seen i) _ _

theorem straight (k i) :
    ‖Height.h g.N (a.query k i-P.Y f)-a.len k i • g.T‖ ≤ 2000*η*a.len k i ∧
    |Height.z g.N (a.query k i-P.Y f)| * P.D f ≤ 2000*η*a.len k i :=
  v.scene.adjust a.tweak v.toRetag i (v.links _ (v.mem i)) _

theorem radial (k i) :
    ‖Height.h g.N (a.query k i-P.Y f)‖ ≤ 2*a.len k i ∧
    |Height.z g.N (a.query k i-P.Y f)| * P.D f ≤ a.len k i := by
  obtain ⟨x,y⟩ := a.straight k i
  have p := show 0 ≤ a.len k i from norm_nonneg _
  have s := mul_le_mul_of_nonneg_right v.scene.tiny p
  have t := (norm_sub_norm_le _ _).trans x
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p,g.normT,mul_one] at t
  exact ⟨by linarith only [t,p,s],by linarith only [y,p,s]⟩

theorem close (k i) : Window g.N (P.Y f) (P.D f) (ρ/2) (a.query k i) := by
  have h := (a.length k i).2.trans (v.scene.long _ v.scene.root _)
  have p := mul_le_mul_of_nonneg_right v.small v.pd.le
  have t := mul_pos v.scene.good v.pd
  refine ⟨by linarith only [(a.radial k i).1,h,p,t],?_⟩
  apply le_of_mul_le_mul_right _ v.pd
  linarith only [(a.radial k i).2,h,p,t]

end Display

end
end Voronoi.ContactOrder
