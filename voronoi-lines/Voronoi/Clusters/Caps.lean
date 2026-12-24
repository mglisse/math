import Voronoi.Clusters.Orient
import Voronoi.Paths.Caps

/-!
# Common caps from one wide short chord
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

def Patches (K η : ℝ) (S : Sample R3 χ) := ∃ D₀ a t, Patch S D₀ a K η ∧ Measurements S a t

def Narrow (K η κ : ℝ) (S : Sample R3 χ) :=
  ∃ D₀ a t, Patch S D₀ a K η ∧ Measurements S a t ∧ Aligned S κ ∧ Paths.Near S a

structure Caps (K η δ B κ : ℝ) : Prop where
  big : 1 ≤ K
  pos : 0 < κ
  small : 1000*κ ≤ 1
  trim : 20*B*κ ≤ 1/20
  slope : 402*κ ≤ δ*((1/20)/2)
  near : 64*(K*η) ≤ κ
  pb : 0 < B

namespace Caps
variable (p : Caps K η δ B κ)
include p

theorem limit (b : Patch S D₀ a K η) (m : Measurements S a t) (l : i ∈ S.M) :
    4*S.d i ≤ κ*S.r i := by
  have v : 64*a i ≤ κ := le_trans (by linarith only [b.thin p.big l]) p.near
  have z := S.positive_r i l
  linarith only [m.short l,mul_le_mul_of_nonneg_right v z.le,mul_pos (m.pa _ l) z]

theorem narrow (h : Guard.Bound (χ:=χ) (Charts K η δ B)) :
    Guard.Bound (χ:=χ) (Narrow K η κ) := by
  obtain ⟨e,l,u,s⟩ := Breadth.Setup.make p.pos p.small
  refine Breadth.by_normals s (rays h) ?_ ?_
  · rintro S ⟨D₀,a,t,b,m,_⟩ i r
    exact p.limit b m r
  rintro S ⟨D₀,a,t,b,m,g,r⟩ I sub cap _
  refine ⟨D₀,a,t,b.sub sub,⟨m.sub sub,p.big,fun _ n => r _ (sub n),
    fun _ n _ x _ z _ y => (cap _ n _ x _ z _ y).trans s.cap⟩,⟨?_,?_,?_⟩⟩
  · intro i n
    change 201*S.d i < S.r i
    have d := sub n
    linarith only [p.limit b m d,mul_le_mul_of_nonneg_right p.small (S.positive_r i d).le,
      S.positive_r i d]
  · intro i x y v
    exact (mul_le_mul_of_nonneg_left (g i (sub v.mem) y v.right i (sub v.mem) x v.left)
      (mul_pos (by norm_num) p.pb).le).trans p.trim
  intro i x y v
  exact (mul_le_mul_of_nonneg_left (g i (sub v.mem) y v.right i (sub v.mem) x v.left)
    (by norm_num)).trans p.slope

theorem patches (h : Guard.Bound (χ:=χ) (Charts K η δ B)) :
    Guard.Bound (χ:=χ) (Patches K η) := by
  refine Paths.by_direction (p.narrow h) p.pos (by linarith only [p.small]) ?_
  rintro S ⟨D₀,a,t,b,m⟩
  refine ⟨a,t,m,fun i l => le_trans (by linarith only [b.thin p.big l]) p.near,?_⟩
  intro I sub N _ _ z v
  exact ⟨D₀,a,t,(b.sub sub).face N,(m.sub sub).face N,z,v⟩

end Caps

end
end Voronoi.Clusters
