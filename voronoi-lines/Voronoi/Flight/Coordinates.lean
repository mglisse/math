import Voronoi.Flight.Transfer

/-!
# Reading all the sample measurements from orthogonal projections
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

theorem coordinates {L : Finset (AffineSubspace ℝ R3)}
    (nz : ∀ i : ↥L, Nonempty i.val) (X : Finset ↥L → R3) [LinearOrder ↥L]
    (n : 1 ≤ Fintype.card ↥L)
    {A : ↥L → Site R3} (a : ∀ i : L, Set.range (A i).atStation = (i.val : Set R3))
    (sk : Skew A) {k} (pk : 1 ≤ k) (cap : k ≤ 2) {B : Finset (Finset ↥L)}
    {s : Colored A B k} (same : ∀ i ∈ B, s.center i = X i) :
    let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,B,s⟩
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let r := fun (I : Finset ↥L) (i : ↥L) => ‖X I-q I i‖
    let m := fun (I : Finset ↥L) (i : ↥L) => (r I i)⁻¹ • (X I-q I i)
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    (∀ i ∈ B, ∀ x, S.Q i x = q i x) ∧ (∀ i ∈ B, S.d i = d i) ∧
    (∀ i ∈ B, ∀ x ∈ i, S.r i = r i x) ∧
    (∀ i ∈ B, ∀ x ∈ i, ContactOrder.normal S i x = m i x) ∧
    ∀ i ∈ B, ∀ x y, Flight.width S i x y = H i x y := by
  intro S q d r m H
  letI : ∀ i : ↥L, Nonempty i.val := nz
  have f (i) (mi : i ∈ B) (x) : S.Q i x = q i x := by
    change (A x).foot (s.center i) = _
    rw [same _ mi]
    exact (Lines.projection (a x) (X i)).symm
  have size (i) (mi : i ∈ B) : S.d i = d i := by
    have eq : (fun x => (A x).foot (s.center i)) = q i := funext (f _ mi)
    change s.diameter i = d i
    rw [← Aspect.diameter (s.mark i mi),eq]
  have radius (i) (mi : i ∈ B) (x) (hx : x ∈ i) : S.r i = r i x := by
    change s.radius i = ‖X i-q i x‖
    rw [← (s.mark i mi).radius x hx,Site.residual,← f i mi]
    change ‖s.center i-(A x).foot (s.center i)‖ = ‖X i-(A x).foot (s.center i)‖
    rw [same i mi]
  have width (i) (mi : i ∈ B) (x y) : Flight.width S i x y = H i x y := by
    rw [Flight.width_eq,f _ mi]
    exact (Lines.distance (a x) _).symm
  have aim (i) (mi : i ∈ B) (x) (hx : x ∈ i) : ContactOrder.normal S i x = m i x := by
    change (S.r i)⁻¹ • (s.center i-S.Q i x) = _
    rw [radius i mi x hx,same i mi,f i mi x]
  exact ⟨f,size,radius,aim,width⟩

end
end Voronoi.Flight
