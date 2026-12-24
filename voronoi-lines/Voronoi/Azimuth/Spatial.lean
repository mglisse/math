import Voronoi.Azimuth.Window

/-!
# The spatial order after reducing the angular diameter
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem equal_band (pd : 0 < D) (pj : 4 ≤ J) (gap : BandGap J S)
    (mi : i ∈ S.M) (mj : j ∈ S.M) (h : length S D i ∈ Set.Icc A (2*A))
    (l : length S D j ∈ Set.Icc A (2*A)) :
    Guard.band S i = Guard.band S j := by
  have a : S.r i ≤ 2*S.r j := by
    apply le_of_mul_le_mul_right _ pd
    unfold length at h l
    linarith only [h.2,l.1]
  have b : S.r j ≤ 2*S.r i := by
    apply le_of_mul_le_mul_right _ pd
    unfold length at h l
    linarith only [l.2,h.1]
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with u|u|u
  · have r := S.positive_r _ mi
    linarith only [r,gap _ mi _ mj u,mul_le_mul_of_nonneg_right pj r.le,b]
  · exact u
  have r := S.positive_r _ mj
  linarith only [r,gap _ mj _ mi u,mul_le_mul_of_nonneg_right pj r.le,a]

theorem within_cell (V : Motion) (c₀ : Setup c ε η J) (pj : 4 ≤ J) (K : ℝ) :
    ∃ (m b : ℕ) (g : ℕ → ℕ), Slow g ∧ ∀ S, Prepared c ε η J K S →
      Ribbon.Cover (fun Y => Ribbon.Schedule Y b (g (levels S.n))) m S := by
  obtain ⟨n,f,h,test⟩ := Travel.direct V
  obtain ⟨M,u⟩ := Paths.spacing 4 c₀.pe
  let b := 2*(V.need+steps V (Descent.reserve n))+1
  let R := 4000*max 1 M+1
  have gap : 4000*max 1 M < R := lt_add_one _
  have fee := ((Slow.const (2^b)).mul ((V.slow V.need).add
    (price_slow V (Descent.slow n h)))).density
  obtain ⟨D₀,pck⟩ := Spatial.packing (R3 × ℝ) (8*R+2)
  obtain ⟨B,pack⟩ := Spatial.packing (R3 × ℝ) 4000
  refine ⟨B*2+1,Orders.Space.need D₀ b,_,fee,?_⟩
  rintro S ⟨D,U,sign,pd,v⟩
  have task := v.tasks V test u
  obtain ⟨a,z⟩ := S.choose_role 0
  let x := fun i => S.Q i (a i)
  obtain ⟨g,d,l,w⟩ := (Transverse.spacing task.toGauge x).group pack
  refine ⟨d,l,?_⟩
  intro I sub ne col
  obtain ⟨i,m⟩ := ne
  let Y := S.piece d i
  have s : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have inside : I ⊆ Y.M := fun _ h => mem_fiber.mpr ⟨sub h,col _ h _ m⟩
  have a₀ : Places Y id (length S D) x g :=
    ⟨task.toGauge.sub s,w.restrict i,fun j hj => ⟨_,(z _ (s hj)).1,rfl⟩⟩
  letI : DecidableEq (R3 × ℝ) := Classical.typeDecidableEq _
  let y := reprPt id (length S D) x g
  obtain ⟨r,inj,lim⟩ := Orders.spatial Y.rank_size (by unfold R; positivity : 0 < R) pck
    (b:=b) (w:=y) (M:=Y.M)
    (fun _ m A => a₀.tally m (task.sub s) gap V (Nat.lt_succ_self _) A)
  refine ⟨r ∘ y,?_,lim.sub (subset_univ _)
    (fun e _ => image_mono _ (occurrences_sub inside e))⟩
  intro j hj k hk eq
  have t := inj (mem_image_of_mem _ (inside hj)) (mem_image_of_mem _ (inside hk)) eq
  obtain ⟨⟨A,_,band⟩,_⟩ := a₀.leaf (inside hk)
  exact equal_band (S:=S) pd pj v.bands (sub hj) (sub hk)
    (band _ (mem_fiber.mpr ⟨inside hj,t⟩)) (band _ (self_fiber y (inside hk)))

end
end Voronoi.Azimuth
