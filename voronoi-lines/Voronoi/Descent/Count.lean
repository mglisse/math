import Voronoi.Descent.Earlier

/-!
# Counting arbitrary nearby diameter drops with a direction for the next return
-/

namespace Voronoi.Descent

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
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

def Framed (J K : ℝ) (S : Sample R3 χ) := Rule K S ∧ BandGap J S ∧ ∃ U, Travel.Cap S U

theorem framed (V : Motion χ) (P : Angles χ) (p : Params c ε η J K H) :
    Guard.Bound (χ:=χ) (Framed J K) := by
  refine (prepared V p.toSetup K).split (Rising.count V P (K:=4*H) (by linarith only [p.one])) ?_
  rintro S ⟨r,v,U,cap⟩
  obtain ⟨l,m⟩ := S.choose_role 0
  let Q := fun i => S.Q i (l i)
  have e : Contact S Q := fun _ h => ⟨_,(m _ h).1,rfl⟩
  let z := fun i => decide (Large S Q H i)
  refine ⟨z,?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ a => (mem_fiber.mp a).1
  by_cases a : z i = true
  · obtain ⟨_,q⟩ := report (H:=H) e sub (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans a))
    exact .inl (q.plan p v r cap)
  exact .inr (p.ordinary e sub (fun _ m f => a ((mem_fiber.mp m).2.symm.trans (decide_eq_true f))))

theorem count (V : Motion χ) (P : Angles χ) {G : Sample R3 χ → Prop} (d : Flight.Stable G)
    (p : Params c ε η J K H) (rule : ∀ {S}, G S → ∀ {a t}, Group S c J a t → Rule K S) :
    Guard.Bound G := by
  obtain ⟨f,s,y⟩ := framed V P p
  refine d.reduce V P p.toSetup ⟨f,s,?_⟩
  rintro S ⟨u,a,t,U,h,b⟩
  exact y S ⟨rule u h,h.bands,U,b⟩

end
end Voronoi.Descent
