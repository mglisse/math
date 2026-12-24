import Voronoi.Rising.Units

/-!
# Using the station comparison at the mark itself
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

variable {p : Units P c ε η J K}

namespace Units
variable (p : Units P c ε η J K) (h : Group S c J a t)
include p h

theorem scale (l : Law K S) (e : Envelope S Q₀ w) :
    ∃ B, Scale S c ε η J K B w := by
  obtain ⟨b,hb⟩ := Stations.caps h.dir h.cap p.narrow
  have prep (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) :
      ∃ s : Bool, ∀ j ∈ S.M, x ∈ j → 10*‖S.Q j x-S.Q i x‖ ≤ S.d i →
        Stations.Large (S.r i) (S.r j) (t i) ‖normal S i x-normal S j x‖ →
        Stations.Turn S i j x (Angular.axes b s) (t i) := by
    obtain ⟨W,d⟩ := Stations.probe h p.tiny mi x mi hx
    refine ⟨Stations.sense b ((S.L x).residual W),?_⟩
    intro j mj xj u v
    exact (Stations.self_link mi hx).compare d hb h mj xj u v (.inr ⟨rfl,le_rfl⟩)
  choose! code hit using prep
  let B : Stations.Data S.label := ⟨S.d,S.d,t,t,code,b⟩
  have high (i) (mi : i ∈ S.M) : S.d i ≤ t i := by
    linarith only [p.thin h mi,S.positive_d _ mi]
  refine ⟨B,⟨p.toSetup,p.large,h.dir,h.cap,hb,h.bands,
      fun _ _ => le_rfl,fun _ _ => le_rfl,high,high,fun _ _ => le_rfl,
      fun _ m => p.thin h m,hit⟩,
    fun _ _ => rfl,fun _ _ => rfl,fun _ m => e.size m,p.pk,e.jumps l h.bands p.banded⟩

end Units

end
end Voronoi.Rising
