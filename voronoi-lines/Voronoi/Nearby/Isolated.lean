import Voronoi.Nearby.Reserve

/-!
# The diameter order when a smaller nearby configuration is absent
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

theorem Isolated.sub (w : Isolated A H γ K ρ S) (h : F ⊆ S.M) :
    Isolated A H γ K ρ (S.within F h) := ⟨w.1.sub h,w.2.sub h⟩

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

/-- The axis is common to all the edges of the graph. Partition
marks according to it after reserving the first block. -/
theorem chart_test (V : Motion χ) :
    Repeated (χ:=χ) (fun S => Isolated A H γ K ρ S ∧ Along (spanC B) H S) := by
  let δ := min (1/100) (ρ/4)
  have pd : 0 < δ := by have h := p.pos; unfold δ; positivity
  have tiny : δ ≤ 1/100 := min_le_left _ _
  have low : 4*δ ≤ ρ := by linarith only [show δ ≤ ρ/4 from min_le_right _ _]
  have yes := p.isolated_near V pd tiny low
  have no := away_test V P p.big p.wide p.cap pd tiny
  refine (yes.either no).partition 2 ?_
  rintro S ⟨w,sm,N,a⟩
  let f := fun i => decide (‖S.W N i‖ ≤ δ*S.d i)
  refine ⟨Bool,f,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,sm.sub sub,N,a.sub sub,fun _ hj =>
      of_decide_eq_true ((eq _ hj).trans z)⟩
  refine .inr ⟨sm.sub sub,N,a.sub sub,?_⟩
  intro j hj
  exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

theorem chart (w : Window A H S) (ne : S.M.Nonempty)
    (low : ∀ i ∈ S.M, ∃ x ∈ i, True ∧ ∀ j ∈ S.M, ‖(S.L x).p‖ ≤ 201*S.d j) :
    Along (spanC B) H S := by
  have good (i) (hi : i ∈ S.M) : Broad S i (cone A) := ⟨A,p.pa,rfl,w.turn _ hi⟩
  have near (i) (hi : i ∈ S.M) (j) (hj : j ∈ S.M) :
      ‖view S i-view S j‖ ≤ cone A*(aperture S i+aperture S j) := by
    obtain ⟨x,hx,_,a⟩ := low _ hi
    obtain ⟨y,hy,_,b⟩ := low _ hj
    exact (good i hi).compare (good j hj) (w.good _ hi) (w.good _ hj)
      hx hy (a _ hj) (b _ hi) (w.cap i hi j hj)
  obtain ⟨N,unit,t⟩ := center w (cone_pos p.pa).le ne near
  exact ⟨w.sm,N,scene w p.pb p.wide unit (fun i hi => (t i hi).trans
    (mul_le_mul_of_nonneg_right (by linarith only [p.enclose]) (w.good _ hi).ap.le))⟩

theorem isolated_test (V : Motion χ) : Repeated (χ:=χ) (Isolated A H γ K ρ) := by
  obtain ⟨R,b,f,slow,test⟩ := p.chart_test V
  refine ⟨max 1 R,b+2,f,slow,?_⟩
  intro q S h D
  by_cases ne : ∃ x y, D.record x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨U,sub,full,base,W,r⟩ := reserve (δ:=201) h.1.sm.1 D (le_refl (b+2)) (by
    intro i hi j _ t
    have d := mul_le_mul_of_nonneg_right (le_max_left 1 R) (S.positive_d i hi).le
    linarith only [t,d]) ne (fun _ _ g => g) (fun _ _ => True) (fun _ _ _ _ _ => .inl trivial)
  have z := h.sub sub
  have c := p.chart z.1.toWindow full base
  have t := test q _ ⟨z,c⟩ (W.take (Nat.le_succ _) (le_max_right _ _))
  exact t.mono fun _ _ g => (r g).take _ _

theorem isolated (V : Motion χ) : Feasible (χ:=χ) 0 (fun _ => Isolated A H γ K ρ) :=
  (p.isolated_test V).count ((Width.band_count V P).mono fun _ _ h => h.2)
    (fun _ w _ h => w.sub h)

end Tuning

end
end Voronoi.Nearby
