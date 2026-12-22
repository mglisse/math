import Voronoi.Pin.Test

/-!
# Ordering marks around the protected contacts in the stretched metric
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

theorem Close.sub (e : Close S N θ ρ i x) (h : F ⊆ S.M) (m : i ∈ F) :
    Close (S.within F h) N θ ρ i x := by
  obtain ⟨y,a,z⟩ := e
  exact ⟨y,⟨m,a.left,a.right,a.ne⟩,z⟩

theorem Close.back (p : 0 < θ) (m : F ⊆ S.M)
    (e : Close ((S.inUnits O one_pos).within F m) N θ ρ i x) : Close S N θ ρ i x := by
  obtain ⟨y,a,z⟩ := e
  refine ⟨y,⟨m a.mem,a.left,a.right,a.ne⟩,?_⟩
  change dist (stretch N θ ((S.inUnits O one_pos).Q i x))
    (stretch N θ ((S.inUnits O one_pos).Q i y)) ≤ ρ*(S.d i/1) at z
  rwa [measure_shift p,div_one] at z

def base (S : Sample R3) (N : R3) (θ ρ : ℝ) (i : Finset S.label) (q : (R3 × R3) × ℝ) :=
  ∃ x ∈ i, Close S N θ ρ i x ∧ q = (stretch N θ (S.Q i x),0)

structure Sites (τ θ ρ : ℝ) (N : R3) (S : Sample R3) (z : Finset S.label → R3) : Prop
    extends Cone τ θ N S where
  normals : Guard.Cap S
  size : Small τ ρ
  contact : ∀ i ∈ S.M, ∃ x ∈ i, Close S N θ ρ i x ∧ z i = S.Q i x
  bands : ∀ i ∈ S.M, ∀ j ∈ S.M, S.r i ≤ 8*S.r j → Guard.band S i ≤ Guard.band S j

namespace Sites
variable (a₀ : Sites τ θ ρ N S z)
include a₀

theorem sub (m : F ⊆ S.M) : Sites τ θ ρ N (S.within F m) z := by
  refine ⟨a₀.toCone.sub m,fun _ h _ u _ l _ v => a₀.normals _ (m h) _ u _ (m l) _ v,
    a₀.size,?_,fun _ h _ l => a₀.bands _ (m h) _ (m l)⟩
  intro i hi
  obtain ⟨x,hx,t,b⟩ := a₀.contact _ (m hi)
  exact ⟨x,hx,t.sub m hi,b⟩

theorem spread (h : i ∈ S.M) (l : x ∈ i) :
    dist (stretch N θ (S.Q i x)) (stretch N θ (z i)) ≤ S.d i := by
  obtain ⟨y,m,_,e⟩ := a₀.contact _ h
  rw [e]
  exact a₀.upper _ h _ l _ m

theorem compare (m : i ∈ S.M) (n : j ∈ S.M) (q : Close S N θ ρ j x)
    (close : dist (stretch N θ (z i)) (stretch N θ (S.Q j x)) ≤ ρ*S.d j) :
    Guard.band S i ≤ Guard.band S j := by
  obtain ⟨y,l,_,r⟩ := a₀.contact i m
  rw [r] at close
  exact a₀.bands _ m _ n (protect a₀.toCone a₀.normals a₀.size q m l close)

theorem same (m : i ∈ S.M) (n : j ∈ S.M)
    (close : dist (plot (stretch N θ) S.d z i) (plot (stretch N θ) S.d z j) ≤
      ρ/100*max (S.d i) (S.d j)) :
    Guard.band S i ≤ Guard.band S j := by
  obtain ⟨x,_,q,r⟩ := a₀.contact _ n
  apply a₀.compare m n q
  rw [← r]
  apply (plot_pos (S:=S)).trans
  apply close.trans
  have t : max (S.d i) (S.d j) ≤ 2*S.d j := by
    rcases le_total (S.d i) (S.d j) with l|l
    · rw [max_eq_right l]; linarith only [S.positive_d _ n]
    rw [max_eq_left l] at close ⊢
    linarith only [close,mul_le_mul_of_nonneg_right a₀.size.tiny (S.positive_d _ m).le,
      plot_d (S:=S) (i:=i) (j:=j) (X₀:=z) (w:=S.d) (T:=stretch N θ),S.positive_d _ m]
  linarith only [mul_le_mul_of_nonneg_left t a₀.size.pr.le,mul_pos a₀.size.pr (S.positive_d _ n)]

end Sites

end
end Voronoi.Pin
