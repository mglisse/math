import Voronoi.Descent.Automatic

/-!
# Travel at a fixed angular resolution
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

/-- The order on positions will only need a return rule inside one
angular cell. Here the spatial width is D times the actual radius. -/
def length (S : Sample R3) (D : ℝ) (i : Finset S.label) := S.r i*D

def Prepared (c ε η J K : ℝ) (S : Sample R3) :=
  ∃ D U sign, 0 < D ∧ Descent.Plan S c ε η J K U (length S D) sign

structure Window (S : Sample R3) (D c η J : ℝ) (U : R3)
    (a t : Finset S.label → ℝ) : Prop where
  pos : 0 < D
  group : Group S c J a t
  cap : Travel.Cap S U
  short : ∀ i ∈ S.M, S.d i ≤ η*(S.r i*D)
  time : ∀ i ∈ S.M, 100000000*(S.r i*D) ≤ t i

namespace Window
variable (v : Window S D c η J U a t)
include v

theorem sub (b : I ⊆ S.M) : Window (S.within I b) D c η J U a t :=
  ⟨v.pos,v.group.sub b,⟨v.cap.unit,fun _ m => v.cap.near _ (b m)⟩,
    fun _ m => v.short _ (b m),fun _ m => v.time _ (b m)⟩

theorem visit (g : Common S (2*D)) (mi : i ∈ S.M) (mx : x ∈ i)
    (mj : j ∈ S.M) (my : x ∈ j) (rise : K*S.r i ≤ S.r j)
    (shift : K*dist (S.Q i x) (S.Q j x) ≤ length S D i)
    (pk : 10000000000000000 ≤ K) :
    Travel.Visit S (t i/8192) i j x := by
  have r := S.positive_r _ mi
  have z := mul_pos r v.pos
  refine ⟨mi,mj,mx,my,(mul_le_mul_of_nonneg_right pk r.le).trans rise,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (g _ mi _ mx _ mj _ my) r.le,v.time _ mi,z]
  rw [← dist_eq_norm,dist_comm]
  unfold length at shift
  have h := le_mul_of_one_le_left (dist_nonneg (x:=S.Q i x) (y:=S.Q j x))
    (show 1 ≤ K by linarith only [pk])
  linarith only [h,shift,z,v.time _ mi]

theorem plan (q : Descent.Params c ε η J K H) (pk : 10000000000000000 ≤ K)
    (g : Common S (2*D)) : Prepared c ε η J K S := by
  have step (i) (mi : i ∈ S.M) (x) (mx : x ∈ i) : ∃ o, Descent.TravelAt S K (length S D i) i x o := by
    have tiny : 8*c ≤ 1 := by
      linarith only [q.smallK,mul_le_mul_of_nonneg_right pk q.pos.le,q.pos]
    have w : Flight.Ready S 8 (t i) (t i/8192) a t :=
      Flight.group v.group (by norm_num) q.cap tiny (by linarith only [pk,q.bands])
        (div_pos (v.group.pt _ mi) (by norm_num)) (by unfold Flight.scale; ring)
    obtain ⟨o,z⟩ := w.run (Flight.pressure v.group mi le_rfl) mx
    exact ⟨o,fun _ m h r d => z _ (v.visit g mi mx m h r d pk)⟩
  choose! sign m using step
  refine ⟨D,U,sign,v.pos,q.toSetup,q.pk,q.smallK,q.bands,v.cap,v.group.bands,v.short,?_,m⟩
  intro i mi j _ h _ _ _ _ _
  apply Plateaus.bands (S.positive_r _ mi)
  apply le_of_mul_le_mul_right _ v.pos
  unfold length at h
  linarith only [h,mul_pos (S.positive_r _ mi) v.pos]

end Window

end
end Voronoi.Azimuth
