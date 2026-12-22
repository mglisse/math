import Voronoi.Windows.Ends

/-!
# All borrowers of one pressure range report its least diameter
-/

namespace Voronoi.Windows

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

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
theorem Kept.borrowers (p : Kept S c ε η J δ a t h I root n) (b : F₀ ⊆ I)
    (other : ∀ i ∈ F₀, i ≠ root i) (d : Axes (χ:=χ) c ε J m) :
    Planned 2 c ε η J m (S.within F₀ (b.trans p.inside)) := by
  obtain ⟨r,v,low⟩ := smallest S h
  have l := b.trans p.inside
  let T := S.within F₀ l
  let w := fun i => S.d (r (root i))
  let a' := fun i => a (root i)*S.d (root i)/w i
  have q := p.toData.sub l
  have f (i) (mi : i ∈ F₀) := p.mem (b mi)
  have pd (i) (mi : i ∈ F₀) : 0 < w i := S.positive_d _ (v.mem _ (f _ mi))
  have small (i) (mi : i ∈ F₀) := p.smaller (b mi) (other _ mi)
  have cheap (i) (mi : i ∈ F₀) : w i ≤ S.d (root i) := low _ (f _ mi)
  have short (i) (mi : i ∈ F₀) : S.d i ≤ η/100000*w i := by
    have e : h i < h (r (root i)) := (small i mi).trans_eq (v.band _ (f i mi)).symm
    have m := v.mem _ (f i mi)
    have g : 1000000*S.d i ≤ δ*w i := p.tiny (l mi) m (p.rise _ (l mi) _ m e).1
    linarith only [g,S.positive_d _ (l mi),mul_le_mul_of_nonneg_right p.low (pd _ mi).le]
  have order (i) (mi : i ∈ F₀) (j) (mj : j ∈ F₀) (e : w i ≤ w j) : h i < h (root j) := by
    have u := p.mono (v.mem _ (f _ mi)) (v.mem _ (f _ mj)) e
    rw [v.band _ (f _ mi),v.band _ (f _ mj)] at u
    exact (small _ mi).trans_le u
  obtain ⟨tag,axis,unit,respond⟩ := d T a' (fun i => t (root i)/2) w (by
    intro i mi x hx
    obtain ⟨V,u,g⟩ := p.answer (f _ mi) (p.path _ (b mi)).2 p.cost hx
    exact ⟨V,u,fun _ e => (Windows.smaller (g _ e) p.setup.pe (pd _ mi) (cheap _ mi)).sub l⟩)
  refine ⟨a',_,w,tag,axis,⟨p.setup,q.dir,q.cap,q.bands,
    fun _ mi => half_pos (p.pt _ (f _ mi)),?_,?_⟩,
    le_rfl,by linarith only [p.setup.tiny],unit,
    fun _ mi => div_pos (mul_pos (p.pa _ (f _ mi)) (S.positive_d _ (f _ mi))) (pd _ mi),
    fun _ mi => .inr (short _ mi),
    fun _ mi _ mj e => p.jump (f _ mi) (f _ mj) (p.order v (f _ mi) (f _ mj) e),
    ?_,?_,fun _ mi _ hx => .inl (respond _ mi _ hx)⟩
  · intro i mi
    exact (mul_le_mul_of_nonneg_left (cheap _ mi) (by norm_num : (0:ℝ) ≤ 32000)).trans
      (p.strong (f _ mi))
  · intro i mi
    change S.d i ≤ w i
    linarith only [short _ mi,pd _ mi,mul_le_mul_of_nonneg_right p.setup.hc (pd _ mi).le]
  · intro i mi j mj band gap x hx hy
    have e := p.order v (f _ mi) (f _ mj) gap
    have y := p.apart (b mi) (b mj) band e ((small _ mi).trans e) hx hy
    exact y.imp_left fun u => (mul_le_mul_of_nonneg_left (cheap _ mi) p.setup.jp.le).trans u
  intro i mi j mj _ e x hx y hy
  have z := p.across (l mi) (f _ mj) (order _ mi _ mj e) hx hy
  refine z.trans ?_
  unfold a'
  rw [mul_assoc,mul_assoc (ε/100000) _ (w j),div_mul_cancel₀ _ (pd _ mj).ne']

end
end Voronoi.Windows
