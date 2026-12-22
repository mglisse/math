import Voronoi.FixedWidth.Report

/-!
# Connecting the fixed-width comparison to the two counting orders
-/

namespace Voronoi.FixedWidth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

namespace Report
variable (p : Report S c ε η J H δ a t I root n)
include p

theorem crossing (m : i ∈ I) (l : j ∈ I) (g : 2*S.d i ≤ report S δ root j)
    (h : x ∈ i) (q : y ∈ i) :
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ ε/100000*1*report S δ root j := by
  have b := p.short (p.sub m) (p.mem l) (g.trans (p.upper l))
  rw [mul_one]
  refine (Height.h_bound (S.L x).unit _).trans ((Aspect.span (p.sub m) h q).trans ?_)
  exact b.trans (mul_le_mul (div_le_div_of_nonneg_right p.setup.eh (by norm_num))
    (p.reduced l) (mul_pos p.pf (S.positive_d _ (p.mem l))).le
      (div_pos p.setup.pe (by norm_num)).le)

theorem prescribed (g : Tagging (χ:=χ) c ε J m) (U : Finset (Finset S.label)) (sub : U ⊆ I)
    (uniform : ∀ i ∈ U, ∀ j ∈ U, i = root i ↔ j = root j) :
    ∃ a t, ∃ tag : Keys S m, ∃ axis, Plan (S.within U (sub.trans p.sub))
      2 c ε η J a t (report S δ root) tag axis := by
  let T := S.within U (sub.trans p.sub)
  let w := report S δ root
  have b : U ⊆ S.M := sub.trans p.sub
  have d (i) (mi : i ∈ U) (x) (hx : x ∈ i) :
      ∃ V, ‖V‖ = 1 ∧ Faces T c ε J H (w i) i x V := by
    obtain ⟨V,l,h⟩ := p.faces (sub mi) hx
    exact ⟨V,l,h.sub b⟩
  obtain ⟨tag,axis,unit,z⟩ := g T H w p.pos
    (fun _ m _ h _ l => p.width (b m) h l) d
  refine ⟨fun _ => 1,pressure H ∘ w,tag,axis,⟨p.setup,
    fun _ mi _ hx _ mj => p.dir _ (b mi) _ hx _ (b mj),
    fun _ mi _ hx _ mj => p.cap _ (b mi) _ hx _ (b mj),
    fun _ mi _ mj => p.bands _ (b mi) _ (b mj),
    fun _ mi => pressure_pos p.pos (p.positive (sub mi)),
    fun _ mi => strong p.pos (p.positive (sub mi)) ((p.wide (b mi)).trans (p.below (sub mi))),
    fun _ mi => p.below (sub mi)⟩,le_rfl,by linarith only [p.setup.tiny],unit,
    fun _ _ => one_pos,fun _ mi => p.type_of (sub mi),?_,?_,
    fun _ mi _ mj gap _ _ hx _ hy => p.crossing (sub mi) (sub mj) gap hx hy,
    fun _ mi _ hx => .inr (z _ mi _ hx)⟩
  · intro i mi j mj e
    have r := p.lift_gap (uniform _ mi _ mj) e
    exact p.jumps (p.mem (sub mi)) (p.mem (sub mj)) r (p.positive (sub mi))
      (p.upper (sub mi)) (p.reduced (sub mj)) e
  intro i mi j mj band e x hx hy
  have r := p.lift_gap (uniform _ mi _ mj) e
  obtain ⟨l,d⟩ := p.affordable (p.mem (sub mi)) (p.mem (sub mj)) r
    (p.positive (sub mi)) (p.upper (sub mi))
  exact p.apart_of le_rfl (sub mi) (sub mj) band r l d hx hy

theorem plan (g : Tagging (χ:=χ) c ε J m) (U : Finset (Finset S.label)) (sub : U ⊆ I)
    (uniform : ∀ i ∈ U, ∀ j ∈ U, i = root i ↔ j = root j) :
    Planned 2 c ε η J m (S.within U (sub.trans p.sub)) := by
  obtain ⟨a,t,tag,axis,h⟩ := p.prescribed g U sub uniform
  exact ⟨a,t,_,tag,axis,h⟩

end Report

end
end Voronoi.FixedWidth
