import Voronoi.Azimuth.Order

/-!
# The scale and the return condition survive changes of direction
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

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem Again.face (N) (g : Again (Bundle.orient S N) x i j) :
    Again S x i j := by
  obtain ⟨y,a,b⟩ := g
  exact ⟨y,⟨a.mem,a.left,a.right,a.ne⟩,⟨b.mem,b.left,b.right,b.ne⟩⟩

theorem normal_face (S : Sample R3) (N i x) : normal (Bundle.orient S N) i x = normal S i x := by
  change (S.r i)⁻¹ • (S.X i-(Bundle.orient S N).Q i x) = _
  rw [Bundle.orient_Q]
  rfl

theorem width_face (S : Sample R3) (N i y z) :
    Flight.width (Bundle.orient S N) i y z = Flight.width S i y z := by
  rw [Flight.width_eq,Flight.width_eq,Bundle.orient_Q]
  change ‖((S.L y).face N).residual (S.Q i z)‖ = _
  rw [Site.residual,((S.L y).face_same N).foot]
  rfl

theorem Check.face (N) (u : Check S B ε) : Check (Bundle.orient S N) B ε := by
  intro i j k l x z a b
  simp only [normal_face,← Flight.width_eq,width_face]
  simpa only [Flight.width_eq] using u _ _ _ _ _ _ (a.face N) (b.face N)

def moving (C₀ : Axial.Mesh p) : Test p where
  property S B := Check S B (p.ε/16)
  sub s h := h.sub s
  face := Check.face
  steps := C₀.steps
  fee _ := Orders.density (16*(4*C₀.cost))
  slow := .const _
  run g := Checks.single (fun unit I => panel C₀ unit g I)

variable {A₀ : Test p}

structure Fits (A₀ : Test p) (S : Sample R3) (D M L₀ : ℝ) : Prop where
  pos : 0 < D
  short : ∀ i ∈ S.M, S.d i ≤ L₀*(S.r i*D)
  time : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    100000000*(S.r i*D)*Flight.width S i y x ≤ S.d i^2
  check : A₀.property S (M*D)

variable {L₀ : ℝ}

theorem stable (A₀ : Test p) (M L₀ : ℝ) :
    Flight.Stable (χ:=none) (fun S => ∃ D, Fits A₀ S D M L₀) := by
  constructor
  · rintro S ⟨D,v⟩ I sub
    exact ⟨D,v.pos,fun _ m => v.short _ (sub m),fun _ m => v.time _ (sub m),A₀.sub sub v.check⟩
  rintro S ⟨D,v⟩ N
  refine ⟨D,v.pos,v.short,?_,A₀.face N v.check⟩
  intro i m x a y b
  rw [width_face]
  exact v.time _ m _ a _ b

theorem Fits.window (v : Fits A₀ S D M η) (g : Group S c J a t) (u : Travel.Cap S U) :
    Window S D c η J U a t := by
  refine ⟨v.pos,g,u,v.short,?_⟩
  intro i m
  obtain ⟨y,e,z,f,w⟩ := (g.band _ m).1
  have b := v.time _ m _ f _ e
  rw [Flight.width_eq] at b
  rw [one_mul] at w
  apply le_of_mul_le_mul_right _ (mul_pos (g.pa _ m) (S.positive_d _ m))
  rw [← mul_assoc (t i),← g.size _ m,← sq]
  exact (mul_le_mul_of_nonneg_left w
    (mul_pos (by norm_num) (mul_pos (S.positive_r _ m) v.pos)).le).trans b

end
end Voronoi.Azimuth
