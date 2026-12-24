import Voronoi.Clusters.Shift

/-!
# Local data of one cluster and the isolated contact
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

/-- The measured length of the shortest pair in the cluster and an
anchor at one of its feet. -/
structure Anchor (S : Sample R3 χ) (D₀ : S.label → Prop) (K : ℝ)
    (i : Finset S.label) (Z : R3) (d : ℝ) : Prop where
  pos : 0 < d
  small : 1000000000*K^2*d ≤ S.d i
  all : ∀ x ∈ i, dist (S.Q i x) Z ≤ S.d i
  span : ∀ ⦃x y⦄, S.Hit i x y → D₀ x → D₀ y →
    d ≤ ShortPairs.length S i x y ∧ ShortPairs.length S i x y ≤ K*d ∧
    dist (S.Q i x) Z ≤ 2*ShortPairs.length S i x y

structure Patch (S : Sample R3 χ) (D₀ : S.label → Prop)
    (a : Finset S.label → ℝ) (K η : ℝ) : Prop where
  anchor : ∀ i ∈ S.M, ∃ Z d, Anchor S D₀ K i Z d
  one : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x ∨ D₀ y
  sep : ∀ ⦃i x y⦄, S.Hit i x y → ¬(D₀ x ∧ D₀ y) → S.d i ≤ 2*ShortPairs.length S i x y
  mate : ∀ i ∈ S.M, ∀ x ∈ i, D₀ x → ∃ u ∈ i, x ≠ u ∧ D₀ u
  tiny : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x → D₀ y → ShortPairs.length S i x y ≤ η*S.d i
  width : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x → D₀ y → a i*S.d i ≤ K*‖side S i x y‖

/-- At each shared pair with an endpoint inside the cluster, choose
one partner at each observation. If the other endpoint is in the
cluster we can use it at both observations. -/
def Facing (S : Sample R3 χ) (D₀ : S.label → Prop) :=
  ∀ ⦃i j x y⦄, S.Hit i x y → S.Hit j x y → D₀ x →
    ∃ u v, S.Hit i x u ∧ S.Hit j x v ∧ D₀ u ∧ D₀ v ∧
    ‖ray S i x u-ray S j x v‖ ≤ 1/64 ∧ (D₀ y → u ∈ j)

structure Chart (S : Sample R3 χ) (D₀ : S.label → Prop) (a t : Finset S.label → ℝ)
    (K η δ B : ℝ) : Prop extends Patch S D₀ a K η where
  setup : ShortPairs.Setup S a t K
  limits : Chords.Limits (1/20) δ B S
  faces : Facing S D₀

theorem Patch.sub (p : Patch S D₀ a K η) {U} (m : U ⊆ S.M) :
    Patch (S.within U m) D₀ a K η := by
  refine ⟨?_,fun _ _ _ e => p.one ⟨m e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.sep ⟨m e.mem,e.left,e.right,e.ne⟩,fun _ h => p.mate _ (m h),
    fun _ _ _ e => p.tiny ⟨m e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.width ⟨m e.mem,e.left,e.right,e.ne⟩⟩
  intro i h
  obtain ⟨Z,d,b⟩ := p.anchor i (m h)
  exact ⟨Z,d,b.pos,b.small,b.all,fun _ _ e => b.span ⟨m e.mem,e.left,e.right,e.ne⟩⟩

theorem Chart.sub (p : Chart S D₀ a t K η δ B) {U} (m : U ⊆ S.M) :
    Chart (S.within U m) D₀ a t K η δ B := by
  refine ⟨p.toPatch.sub m,⟨p.setup.toMeasurements.sub m,p.setup.big,
    fun _ h => p.setup.tilt _ (m h),fun _ h _ l _ n => p.setup.normals _ (m h) _ l _ (m n)⟩,
    p.limits.sub m,?_⟩
  intro i j x y e f l
  obtain ⟨u,v,g,h,z,w,t,q⟩ := p.faces ⟨m e.mem,e.left,e.right,e.ne⟩
    ⟨m f.mem,f.left,f.right,f.ne⟩ l
  exact ⟨u,v,⟨e.mem,g.left,g.right,g.ne⟩,⟨f.mem,h.left,h.right,h.ne⟩,z,w,t,q⟩

end
end Voronoi.Clusters
