import Voronoi.Stations.Obstacle

/-!
# Choosing a transverse obstacle before seeing the second sphere
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The full projection may be a diameter away from the contact.
Use just one thousandth of that step. -/
theorem shorten (m : k ∈ S.M) (l : u ∈ k) (v₀ : v ∈ k) (x : S.label) :
    ∃ W, Obstacle S k W ∧
      ‖(S.L x).residual ((S.L u).foot (S.Q k v))‖ ≤ 2000*‖(S.L x).residual W‖ := by
  let Z := (S.L u).foot (S.Q k v)
  let T := (S.L u).station (S.Q k v)-(S.L u).station (S.X k)
  have e : Z-S.Q k u = T • (S.L u).u := by
    simp only [Z,T,Sample.Q,Site.foot,Site.atStation,add_sub_add_left_eq_sub,sub_smul]
  have short : |T| ≤ S.d k := by
    have d := Aspect.station (S.L u) (S.Q k v) (S.Q k u)
    change ‖Z-(S.L u).atStation ((S.L u).station ((S.L u).atStation _))‖ ≤ _ at d
    rw [Site.station_at] at d
    have h : ‖Z-S.Q k u‖ ≤ S.d k := d.trans (Aspect.span m l v₀)
    rwa [e,norm_smul,Real.norm_eq_abs,(S.L u).unit,mul_one] at h
  let W := S.Q k u+(T/1000) • (S.L u).u
  have point : Obstacle S k W := by
    refine ⟨u,l,T/1000,?_,rfl⟩
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [short]
  let R := (S.L x).residual
  have eq : R Z = (1000:ℝ) • R W - (999:ℝ) • R (S.Q k u) := by
    have w : Z-S.Q k x = (1000:ℝ) • (W-S.Q k x)-(999:ℝ) • (S.Q k u-S.Q k x) := by
      rw [show Z = T • (S.L u).u+S.Q k u from sub_eq_iff_eq_add.mp e]
      unfold W
      module
    unfold R
    rw [← projected S k,w,map_sub,map_smul,map_smul,projected,projected]
  have a : ‖R Z‖ ≤ 1000*‖R W‖+999*‖R (S.Q k u)‖ := by
    rw [eq]
    refine (norm_sub_le ..).trans_eq ?_
    norm_num [norm_smul]
  rcases le_total ‖R W‖ ‖R (S.Q k u)‖ with h|h
  · exact ⟨_,at_contact m l,show ‖R Z‖ ≤ 2000*‖R (S.Q k u)‖ from by
      linarith only [a,h,norm_nonneg (R (S.Q k u))]⟩
  exact ⟨_,point,show ‖R Z‖ ≤ 2000*‖R W‖ from by linarith only [a,h,norm_nonneg (R W)]⟩

structure Probe (S : Sample R3 χ) (k : Finset S.label) (z x : S.label) (H : ℝ) (W : R3) : Prop where
  obs : Obstacle S k W
  wide : H ≤ 8000*‖(S.L x).residual W‖
  arm : ∃ y ∈ k, S.d k ≤ 2*‖S.Q k y-S.Q k z‖ ∧
    ‖(S.L x).residual (S.Q k y)‖ ≤ ‖(S.L x).residual W‖

theorem probe (g : Group S c J a t) (small : 1000*c ≤ 1) (m : k ∈ S.M) (z : S.label)
    (mi : i ∈ S.M) (mx : x ∈ i) :
    ∃ W, Probe S k z x (a k*S.d k) W := by
  have close : ∀ u ∈ k, ‖(S.L x).u-(S.L u).u‖ ≤ 1/1000 := fun u l =>
    (g.dir _ mi _ mx _ m _ l).trans (by linarith only [small])
  obtain ⟨Z,⟨⟨u,l,v,h,rfl⟩,w⟩⟩ := FixedWidth.probe (S:=S) close
    (H:=a k*S.d k) (by simpa only [one_mul] using (g.band _ m).1)
  rw [projected] at w
  obtain ⟨W,o,e⟩ := shorten m l h x
  obtain ⟨y,d,r⟩ := Travel.arm m z
  have b : a k*S.d k ≤ 8000*‖(S.L x).residual W‖ := by linarith only [w,e]
  rcases le_total ‖(S.L x).residual (S.Q k y)‖ ‖(S.L x).residual W‖ with q|q
  · exact ⟨_,o,b,y,d,r,q⟩
  exact ⟨_,at_contact m d,by linarith only [b,q],y,d,r,le_rfl⟩

end
end Voronoi.Stations
