import Voronoi.Lending.Choose
import Voronoi.Stations.Report

/-!
# Giving roots the largest diameter and borrowers the least
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}

namespace Kept
variable (d₀ : Kept S c ε η J δ a t g I root)
include d₀

theorem roots (l : F₀ ⊆ I) (fixed : ∀ i ∈ F₀, i = root i)
    (low : 100*c ≤ (P.atQ 0).δ) (size : Windows.Sized P S t g) :
    Roots P c ε η J (S.within F₀ (l.trans d₀.inside)) := by
  obtain ⟨r,v,high⟩ := Windows.extreme S g S.d
  have u := l.trans d₀.inside
  let w := S.d ∘ r
  have fit (i) (mi : i ∈ F₀) : S.d i ≤ w i ∧ w i ≤ t i := by
    refine ⟨high _ (u mi),?_⟩
    have m := v.mem _ (u mi)
    have h := (size.high _ m).trans ((v.band _ (u mi)).trans_le (size.low _ (u mi)))
    change S.d (r i) ≤ t i
    linarith only [h,mul_le_mul_of_nonneg_right (Width.pos_cut (P.atQ 0))
      (S.positive_d _ m).le,S.positive_d _ m]
  have ord (i) (mi : i ∈ F₀) (j) (mj : j ∈ F₀) (e : 2*w i ≤ w j) :
      g (root i) < g (root j) := by
    rw [← fixed _ mi,← fixed _ mj]
    exact d₀.toOrdinary.group_order v (u mi) (u mj) e
  obtain ⟨B,h,v₀,_⟩ := d₀.report l fit (fun _ m =>
    .inl ⟨fixed _ m,congrArg t (fixed _ m)⟩) ord
  refine ⟨B,h,?_⟩
  rw [v₀]
  exact d₀.toOrdinary.terminal low size v high u

theorem borrowers (l : F₀ ⊆ I) (ne : ∀ i ∈ F₀, i ≠ root i) :
    Borrowers c ε η J (S.within F₀ (l.trans d₀.inside)) := by
  obtain ⟨r,v,low⟩ := Windows.smallest S g
  let w := S.d ∘ r ∘ root
  let p := S.d ∘ root
  have u (i) (mi : i ∈ F₀) := d₀.mem (l mi)
  have short (i) (mi : i ∈ F₀) : S.d i ≤ η/100000*w i := by
    have m := v.mem _ (u i mi)
    have h := (d₀.smaller (l mi) (ne i mi)).trans_eq (v.band _ (u i mi)).symm
    change S.d i ≤ η/100000*S.d (r (root i))
    have z := d₀.inside (l mi)
    linarith only [d₀.gap z m h,d₀.toOrdinary.le z,S.positive_d _ z,
      mul_le_mul_of_nonneg_right d₀.low (S.positive_d _ m).le]
  have fit (i) (mi : i ∈ F₀) : S.d i ≤ w i ∧ w i ≤ p i := by
    have d : 0 < w i := S.positive_d _ (v.mem _ (u i mi))
    exact ⟨by linarith only [short _ mi,d,mul_le_mul_of_nonneg_right d₀.setup.hc d.le],
      low _ (u i mi)⟩
  obtain ⟨B,h,e,b⟩ := d₀.report l fit (fun _ m => .inr ⟨ne _ m,rfl⟩)
    (fun _ mi _ mj => d₀.toOrdinary.group_order v (u _ mi) (u _ mj))
  refine ⟨B,h,?_⟩
  rw [e,b]
  exact ⟨fun _ m => (fit _ m).2,short⟩

end Kept

def Grouped (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t g δ, Falling.Ordinary S c ε η J δ a t g ∧ Windows.Sized P S t g

theorem grouped_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Grouped P c ε η J) (Agreement.Bound j₀) := by
  obtain ⟨n,f,h,d⟩ := Synchrony.local_test_at P pz p₀.pos low
  have v : AngleTest (χ:=χ) c (n+1) f := d
  let R := fun S : Sample R3 χ => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Roots P c ε η J (S.piece z i) ∨ Borrowers c ε η J (S.piece z i)
  have both : Guard.Bound (χ:=χ) R (Agreement.Bound j₀) :=
    (roots V P pv pz p₀ v h).split (borrowers V pv p₀ v h) (fun _ u => u)
  obtain ⟨C,u⟩ := Lending.partition
  refine both.partition C ?_
  rintro S ⟨a,t,g,δ,b,size⟩
  obtain ⟨r,β,k,cap,all⟩ := u S b
  refine ⟨β,k,cap,?_⟩
  intro j mj
  have q := all _ mj
  let I := (S.piece k j).M
  let z := fun i => decide (i = r i)
  refine ⟨z,?_⟩
  intro i _
  let U := ((S.piece k j).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (u : j ∈ U) : z j = z i := (mem_fiber.mp u).2
  by_cases e : z i = true
  · exact .inl (q.roots sub (fun _ m => of_decide_eq_true ((col _ m).trans e)) low size)
  exact .inr (q.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))))

theorem grouped (V : Motion χ) (P : Angles χ) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Grouped P c ε η J) := 
  (grouped_at V P (V.slow _).iterated P.slow.iterated p₀ low).classical_rate

end
end Voronoi.Stations
