import Voronoi.Transverse.Charts

/-!
# A bounded density test at separated diameter blocks
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

structure Setup (V : Motion χ) (τ K η ε B : ℝ) (t : Log.Arc.Family R3 (C₀ K B) (c₀ η) η χ)
    (R δ : ℝ) (b : ℕ) : Prop where
  plan : Parameters τ K η ε B
  demand : Demand K η ε B R
  step : t.K ≤ R
  tiny : δ ≤ t.δ
  small : δ ≤ η/4
  pos : 0 < δ
  big : 80400 ≤ R
  moves : 100*201 ≤ δ*R
  enough : 2*V.need ≤ b
  many : t.b+2 ≤ b

variable {V₀ : Motion χ} {t : Log.Arc.Family R3 (C₀ K B) (c₀ η) η χ}
  {F : S.label → S.label → Prop} {r s : Fin (S.k+2)}

theorem setting (V : Motion χ) (p : Parameters τ K η ε B)
    (t : Log.Arc.Family R3 (C₀ K B) (c₀ η) η χ) :
    ∃ R δ b, Setup V τ K η ε B t R δ b := by
  let δ := min t.δ (η/4)
  have pd : 0 < δ := lt_min t.pos (by linarith only [p.toRatios.pe])
  let R := max (max 80400 (100*201/δ)) (max t.K (max (gap K η B) (201/ε)))
  have big : 80400 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have e : max (gap K η B) (201/ε) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨R,δ,2*V.need+(t.b+2),p,⟨by linarith only [big],(le_max_left _ _).trans e,
    (div_le_iff₀' p.small_offset).mp ((le_max_right _ _).trans e)⟩,
    (le_max_left _ _).trans (le_max_right _ _),min_le_left _ _,min_le_right _ _,pd,big,
    (div_le_iff₀' pd).mp ((le_max_right _ _).trans (le_max_left _ _)),
    Nat.le_add_right _ _,Nat.le_add_left _ _⟩

theorem Setup.one {u : R3 → α} {v : R3 → β}
    (a : Setup V₀ τ K η ε B t R δ b)
    (h : Positioned S) (sep : Separated τ S)
    (mesh : Plan (H₀ K B) u v) (A : Series S S.d b R)
    (c : Bool × α × β × Bool × Bool) (color : RoleGraph S F r s)
    (w : Log.Common.Picks A (tag S (H₀ K B) δ u v) c F) :
    Sparse univ F q (V₀.price V₀.need (levels S.n)+t.l) := by
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  let U := S.M.filter fun i => ∃ x y, F x y ∧ S.Hit i x y ∧ tag S (H₀ K B) δ u v i x y = c
  have sub : U ⊆ S.M := filter_subset _ _
  let T := S.within U sub
  obtain ⟨Z,hz⟩ := narrow A sub ne (by
    intro x y g k
    obtain ⟨i,hi,m,d⟩ := w g k
    exact ⟨i,hi,m,mem_filter.mpr ⟨m.mem,x,y,g,m,d⟩⟩)
  have o (i) (hi : i ∈ U) :
      ∃ x y, F x y ∧ T.Hit i x y ∧ tag T (H₀ K B) δ u v i x y = c := by
    obtain ⟨x,y,g,m,d⟩ := (mem_filter.mp hi).2
    exact ⟨x,y,g,⟨hi,m.left,m.right,m.ne⟩,d⟩
  have roles : RoleGraph T F r s := ⟨color.diff,fun _ _ g => color.color g⟩
  rcases charts a.plan (h.sub sub) (sep.sub sub) mesh roles o with large|⟨cap,fix⟩
  · have g : (80400:ℝ) ≤ R := a.big
    have bd := (Z.take a.enough (le_refl R)).advancing_with (V₀.test q) le_rfl (c:=1/4)
      (C:=201) (by norm_num) (by norm_num) (by linarith only [g]) large.1.1
      (fun i hi j hj gap => LargeDiameter.advance large i hi j hj
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [g])
          (T.positive_d i hi).le) gap))
    exact (bd.mono fun _ _ z => (hz z).take a.enough le_rfl).grow (Nat.le_add_right _ _)
  exact cap.estimate a.plan a.demand t a.step a.small a.tiny V₀ a.pos a.moves
    (by have z := a.enough; omega) a.many Z hz fix

/-- The gap and the number of blocks are fixed independently of the size
of the input and of the density parameter. -/
theorem diameters (V : Motion χ) (pt : 0 < τ) :
    ∃ (R : ℝ) (b : ℕ) (f : ℕ → ℕ), 1 ≤ R ∧ Slow f ∧
      ∀ (q : ℕ) (S : Sample R3 χ), Positioned S → Separated τ S →
        ∀ A : Series S S.d b R, Sparse univ A.record q (f (levels S.n)) := by
  obtain ⟨K,η,ε,B,p⟩ := parameters pt
  letI := Exposure.geometry χ
  have large : 201 ≤ C₀ K B := by unfold C₀; linarith only [span_pos p.toRatios]
  have pc : 0 < c₀ η := by unfold c₀; linarith only [p.toRatios.pe]
  have sc : c₀ η ≤ 1/100 := by unfold c₀; linarith only [p.small_angle]
  obtain ⟨t⟩ := Geometry.mixed (χ:=χ) large pc sc p.toRatios.pe p.small_angle
  obtain ⟨R,δ,b,a⟩ := setting V p t
  obtain ⟨m,u,i⟩ := Exponent.mesh R3 (H₀ K B+201) (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨n,v,j⟩ := Exponent.mesh R3 1 one_pos
  let w := Fintype.card (Bool × Fin m × Fin n × Bool × Bool)
  let l := w*b+1
  have g := (Slow.const 16).mul ((Slow.const (w^l)).mul ((V.slow V.need).add (Slow.const t.l)))
  refine ⟨R,l,_,a.demand.one,g,?_⟩
  intro q S h sep A
  have d := Log.Common.coded A (tag S (H₀ K B) δ u v) (F:=fun _ _ => True) (n:=b)
    (Nat.lt_succ_self _)
    (fun Y c _ _ _ r _ o => a.one (q:=q) h sep ⟨i,j⟩ (Y.take (Nat.le_succ _) le_rfl) c r
      (fun _ _ e _ => o e _))
  exact d.mono fun _ _ z => ⟨trivial,z⟩

end
end Voronoi.Transverse
