import Voronoi.Soft.Model

/-!
# A cluster with a local condition on each short pair
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

def factor (K : ℝ) := 1000000*K
def scale (B : ℝ) := 100+100*B

theorem factor_big (k : 1 ≤ K) : 1 ≤ factor K := by unfold factor; linarith only [k]

def gap (S : Sample R3 χ) (x y : S.label) := Bundle.gap (S.L y).u (S.L x).u

/-- A transverse direction gives the comparison at both ends. -/
def Steady (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (i : Finset S.label) (x u : S.label) :=
  a i*ShortPairs.length S i x u ≤ K*size S i x u ∧ gap S x u*S.d i ≤ K*size S i x u

/-- Alternatively the two points at distance T on the neighbor
control the entire turn. The first inequality lets T cover the
displacement anywhere along the path. -/
def Room (S : Sample R3 χ) (a : Finset S.label → ℝ) (K B : ℝ)
    (i : Finset S.label) (x u : S.label) :=
  ∃ T : ℝ, S.d i ≤ factor K*T ∧ 64*‖side S i x u‖ ≤ gap S x u*T ∧
    1000000*scale B*a i*T ≤ gap S x u*S.d i

structure Patch (S : Sample R3 χ) (D₀ : S.label → Prop)
    (a : Finset S.label → ℝ) (K η B : ℝ) : Prop where
  anchor : ∀ i ∈ S.M, ∃ Z d, Clusters.Anchor S D₀ (factor K) i Z d
  one : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x ∨ D₀ y
  sep : ∀ ⦃i x y⦄, S.Hit i x y → ¬(D₀ x ∧ D₀ y) → S.d i ≤ 2*ShortPairs.length S i x y
  mate : ∀ i ∈ S.M, ∀ x ∈ i, D₀ x → ∃ u ∈ i, x ≠ u ∧ D₀ u
  tiny : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x → D₀ y → ShortPairs.length S i x y ≤ η*S.d i
  pair : ∀ ⦃i x y⦄, S.Hit i x y → D₀ x → D₀ y →
    Steady S a K i x y ∨ Room S a K B i x y

/-- At each shared pair with an endpoint inside the cluster, choose
one partner at each observation. If the other endpoint is in the
cluster we can use it at both observations. -/
def Facing (S : Sample R3 χ) (D₀ : S.label → Prop) (a : Finset S.label → ℝ) (K : ℝ) :=
  ∀ ⦃i j x y⦄, S.Hit i x y → S.Hit j x y → D₀ x →
    ∃ u v, S.Hit i x u ∧ S.Hit j x v ∧ D₀ u ∧ D₀ v ∧
    (Steady S a K i x u ↔ Steady S a K j x v) ∧
    ‖ray S i u x-ray S j v x‖ ≤ 1/100 ∧ (D₀ y → u = v)

structure Chart (S : Sample R3 χ) (D₀ : S.label → Prop) (a t : Finset S.label → ℝ)
    (K η δ B : ℝ) : Prop extends Patch S D₀ a K η B where
  setup : ShortPairs.Setup S a t K
  limits : Chords.Limits (1/20) δ B S
  thin : ∀ i ∈ S.M, scale B*a i ≤ 1
  faces : Facing S D₀ a K

theorem Patch.sub (p : Patch S D₀ a K η B) {U} (m : U ⊆ S.M) :
    Patch (S.within U m) D₀ a K η B := by
  refine ⟨?_,fun _ _ _ e => p.one ⟨m e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.sep ⟨m e.mem,e.left,e.right,e.ne⟩,fun _ h => p.mate _ (m h),
    fun _ _ _ e => p.tiny ⟨m e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.pair ⟨m e.mem,e.left,e.right,e.ne⟩⟩
  intro i h
  obtain ⟨Z,d,b⟩ := p.anchor i (m h)
  exact ⟨Z,d,b.pos,b.small,b.all,fun _ _ e => b.span ⟨m e.mem,e.left,e.right,e.ne⟩⟩

theorem Chart.sub (p : Chart S D₀ a t K η δ B) {U} (m : U ⊆ S.M) :
    Chart (S.within U m) D₀ a t K η δ B := by
  refine ⟨p.toPatch.sub m,⟨p.setup.toMeasurements.sub m,p.setup.big,
    fun _ h => p.setup.tilt _ (m h),fun _ h _ l _ n => p.setup.normals _ (m h) _ l _ (m n)⟩,
    p.limits.sub m,fun _ h => p.thin _ (m h),?_⟩
  intro i j x y e f l
  obtain ⟨u,v,g,h,z,w,k,t,q⟩ := p.faces ⟨m e.mem,e.left,e.right,e.ne⟩
    ⟨m f.mem,f.left,f.right,f.ne⟩ l
  exact ⟨u,v,⟨e.mem,g.left,g.right,g.ne⟩,⟨f.mem,h.left,h.right,h.ne⟩,z,w,k,t,q⟩

end
end Voronoi.Soft
