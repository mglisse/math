import Voronoi.Breadth.Tasks
import Voronoi.Ribbon.Spatial

/-!
# Combining the two choices of effective diameter
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Schedule Cover bounded_colors)
variable {m l₀' : ℕ}

def Enlarged (c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ w, ∃ tag : Keys S n, ∃ val φ, Small S c ε η J w tag val φ

theorem enlarged (V : Motion χ) (p : Setup c ε η J) (s : Slow f) (t : Trial (χ:=χ) c ε η J n m f) :
    Guard.Bound (χ:=χ) (Enlarged c ε η J n) := by
  obtain ⟨a,cut⟩ := boxes p t
  refine Ribbon.spatial_radius (R3 × R3) V (a:=steps V m) (b:=m+1) (m:=a) (R:=20100/η)
    (price_slow V s) s.density ?_
  rintro S ⟨w,tag,val,φ,h⟩
  refine ⟨φ,w,h.tasks V t _ (fun _ _ _ => trivial),?_⟩
  exact fun _ sub Z => cut _ _ _ _ _ Z (h.sub sub)

theorem tracked (V : Motion χ) (P : Angles χ) (p : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    {Q : Sample R3 χ → Prop} (d : ∀ (S : Sample R3 χ), Q S → Track S c ε η J n) : Guard.Bound (χ:=χ) Q := by
  obtain ⟨m,f,s,t⟩ := pinned P p g n
  have test : Trial (χ:=χ) c ε η J n m f := t
  refine (original V P s test).split (enlarged V p s test) ?_
  intro S h
  obtain ⟨w,tag,val,φ,v⟩ := d S h
  let r := fun i => decide (S.d i = w i)
  refine ⟨r,?_⟩
  intro i _
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece r i).M) : r j = r i := (mem_fiber.mp m).2
  by_cases e : r i = true
  · exact .inl ⟨w,tag,val,φ,v.sub sub,fun _ l => of_decide_eq_true ((eq _ l).trans e)⟩
  exact .inr ⟨w,tag,val,φ,v.sub sub,fun j l => (v.kind _ (sub l)).resolve_left
    (fun z => e ((eq j l).symm.trans (decide_eq_true z)))⟩

theorem started (V : Motion χ) (P : Angles χ) (p : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (Start c J) := by
  obtain ⟨n,d⟩ := begin_course p
  exact tracked V P p g d

end
end Voronoi.Breadth

