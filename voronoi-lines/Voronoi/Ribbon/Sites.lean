import Voronoi.Ribbon.Barrier

/-!
# Windows at all contacts using one wide pair at each mark
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def Matches (S : Sample R3 χ) (N Z : R3) (c h : ℝ) (i j : Finset S.label) (x u : S.label) :=
  ‖point S N Z i x-point S N Z j u‖ ≤ c*h/100

structure Sites (P : Angles χ) (S : Sample R3 χ) (N Z : R3) (c ε M θ h : ℝ)
    (z : Finset S.label → R3) : Prop extends Body P S N Z c ε M θ h where
  normals : Guard.Cap S
  bands : ∀ i ∈ S.M, ∀ j ∈ S.M, S.r i ≤ 4*jump M*S.r j → Guard.band S i ≤ Guard.band S j
  contact : ∀ i ∈ S.M, ∃ x ∈ i, z i = S.Q i x
  pair : ∀ i ∈ S.M, ∀ j ∈ S.M, ∃ x y u v,
    S.Hit i x y ∧ u ∈ j ∧ v ∈ j ∧
    4*c*h ≤ θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ∧
    Matches S N Z c h i j x u ∧ Matches S N Z c h i j y v

namespace Sites
variable (p : Sites P S N Z c ε M θ h z)
include p

theorem data (O : R3) (a : I ⊆ S.M) (base : 4*θ*dist (stretch N θ 0) (stretch N θ (Z-O)) ≤ h) :
    SiteData P ((S.inUnits O one_pos).within I a) c ε M h θ := by
  let T := (S.inUnits O one_pos).within I a
  have b : Body P T N (Z-O) c ε M θ h := (p.shift O).sub a
  have d := b.patch base
  refine ⟨p.tune,d,b.fit,?_⟩
  intro i j m n cap
  obtain ⟨x,y,u,v,e,l,r,w,g,k⟩ := p.pair i (a m.mem) j (a n.mem)
  have f : T.Hit i x y := ⟨m.mem,e.left,e.right,e.ne⟩
  refine d.upper f (d.standard m e.left) (d.standard m e.right)
    (d.standard n l) (d.standard n r) (b.gap m f ?_)
    (b.nearby m.mem n.mem e.left l (m.size _ e.left) (n.size _ l) ?_)
    (b.nearby m.mem n.mem e.right r (m.size _ e.right) (n.size _ r) ?_) cap
  · change _ ≤ θ*dist (stretch N θ ((S.inUnits O one_pos).Q i x))
      (stretch N θ ((S.inUnits O one_pos).Q i y))
    rw [measure_shift p.pt]
    exact w
  · change ‖point (S.inUnits O one_pos) N (Z-O) i x-point (S.inUnits O one_pos) N (Z-O) j u‖ ≤ _
    rw [point_shift,point_shift]
    exact g
  change ‖point (S.inUnits O one_pos) N (Z-O) i y-point (S.inUnits O one_pos) N (Z-O) j v‖ ≤ _
  rw [point_shift,point_shift]
  exact k

theorem spread (m : i ∈ S.M) (l : x ∈ i) : dist (S.Q i x) (z i) ≤ S.d i := by
  obtain ⟨y,a,e⟩ := p.contact _ m
  rw [e]
  exact (S.s.mark _ m).spread _ l _ a

theorem safe (m : i ∈ S.M) (e : x ∈ i) (n : j ∈ S.M)
    (near : dist (z j) (S.Q i x) ≤ 5*(ε/100)*S.d i) (size : S.d j ≤ 2*S.d i) :
    Guard.band S j ≤ Guard.band S i := by
  obtain ⟨w,a₀,c₀⟩ := p.contact _ n
  let O := z j
  let Y := S.inUnits O one_pos
  have change₀ : ∀ k, Y.d k = S.d k := fun k => div_one _
  apply p.bands j n i m
  suffices Y.r j ≤ 4*jump M*Y.r i by
    change S.r j/1 ≤ 4*jump M*(S.r i/1) at this
    rwa [div_one,div_one] at this
  have foot (k) (u) : ‖Y.Q k u‖ = dist (S.Q k u) (z j) := Sample.shift _ _ _ _
  have norm : Guard.Cap Y := by
    intro k mk a ha l ml b hb
    unfold Y
    rw [Guard.normal_shift,Guard.normal_shift]
    exact p.normals _ mk _ ha _ ml _ hb
  have q₀ : 4*θ*dist (stretch N θ 0) (stretch N θ (Z-O)) ≤ h := by
    unfold O
    rw [c₀]
    exact p.origin n a₀
  refine barrier (S:=Y) (p.data O (I:=S.M) (by exact fun _ l => l) q₀)
    norm (p.shift O).length m n e a₀ ?_ ?_ ?_
  · rw [foot,change₀,dist_comm]
    linarith only [near,mul_le_mul_of_nonneg_right p.tune.limit (S.positive_d _ m).le,
      S.positive_d _ m]
  · rw [foot,c₀,dist_self]
  rw [change₀,change₀]
  exact size

theorem same (m : i ∈ S.M) (n : j ∈ S.M)
    (near : dist (place S z j) (place S z i) ≤ ε/100*max (S.d j) (S.d i)) :
    Guard.band S j ≤ Guard.band S i := by
  obtain ⟨x,a,q⟩ := p.contact _ m
  have high : max (S.d j) (S.d i) ≤ 2*S.d i := by
    rcases le_total (S.d j) (S.d i) with g|g
    · rw [max_eq_right g]; linarith only [S.positive_d _ m]
    rw [max_eq_left g] at near ⊢
    linarith only [near,mul_le_mul_of_nonneg_right p.tune.limit (S.positive_d _ n).le,
      limit_d (S:=S) (i:=j) (j:=i) (X₀:=z),S.positive_d _ n]
  refine p.safe m a n ?_ ((le_max_left _ _).trans high)
  rw [← q]
  linarith only [near,mul_le_mul_of_nonneg_left high p.tune.pe.le,
    limit_pos (S:=S) (i:=j) (j:=i) (X₀:=z),mul_pos p.tune.pe (S.positive_d i m)]

end Sites

end
end Voronoi.Ribbon

