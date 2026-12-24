import Voronoi.Lending.Bands
import Voronoi.Stations.Kept
import Voronoi.Breadth.Loans

/-!
# Contacts on lines and their scaled normals
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths Stations
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}


def tolerance : ℝ := 1/200000000

theorem layout (b : Falling.Ordinary S c ε η J δ a t g) :
    ∃ w, Layout S.M (data S) S.d (fun i => J*t i) g w (tolerance/8) := by
  obtain ⟨r,v,low⟩ := Windows.smallest S g
  let w (i) := tolerance/8*S.d (r i)
  refine ⟨w,fun _ m => data_size m,S.positive_d,by norm_num [tolerance],
    by norm_num [tolerance],fun _ m => mul_le_mul_of_nonneg_left (low _ m)
    (by norm_num [tolerance]),?_,?_⟩
  · intro i mi j mj h
    unfold w
    rw [v.same i mi j mj h]
  intro i mi j mj h
  have n := v.mem _ mj
  have e := h.trans_eq (v.band j mj).symm
  have z := mul_le_of_le_one_left (S.positive_d _ n).le (b.low.trans b.setup.hc)
  unfold w tolerance
  constructor
  · linarith only [b.gap mi n e,b.le mi,z,S.positive_d _ mi]
  linarith only [b.cross _ mi _ n e,z,S.positive_d _ n]

theorem near_root (m : i ∈ S.M) (l : j ∈ S.M)
    (b : Guard.band S j = Guard.band S i) (a : Uses (data S) S.d (tolerance/8) i j)
    (v : x ∈ i) : ∃ z, Stations.Link S i j x z := by
  have u := of_uses (by norm_num [tolerance] : 0 < tolerance) (by norm_num [tolerance]) m l b a
  obtain ⟨z,h,t,k⟩ := u.close _ v
  have s := within_band l m b
  refine ⟨z,m,l,v,h,s,within_band m l b.symm,?_,?_⟩
  · rw [norm_sub_rev]
    unfold tolerance at t
    linarith only [t,S.positive_d _ l]
  rw [norm_sub_rev]
  unfold tolerance at k
  linarith only [k,mul_le_mul_of_nonneg_right s (norm_nonneg (normal S i x-normal S j z))]

end
end Voronoi.Lending
