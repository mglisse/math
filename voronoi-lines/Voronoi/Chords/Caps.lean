import Voronoi.Chords.Constants

/-!
# Orienting the lines and separating off the transverse witnesses
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {κ : ℝ}

def ChordsAt (τ : ℝ) (S : Sample R3 χ) :=
  ∀ ⦃i x y⦄, S.Hit i x y → τ*S.d i ≤ dist (S.Q i x) (S.Q i y)

def Cap (τ κ : ℝ) (S : Sample R3 χ) :=
  ChordsAt τ S ∧ ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, gap (S.L x).u (S.L y).u ≤ κ

theorem face (p : Parameters P c B A K R) (t : 5*c ≤ τ)
    (u : 20*B*(4*κ) ≤ c) (v : 402*(4*κ) ≤ (P.atQ 0).δ*(c/2))
    (h : ChordsAt τ S) (a : ∀ i ∈ S.M, 201*S.d i < S.r i)
    (n : ‖N‖ = 1) (near : ∀ i ∈ S.M, ∀ x ∈ i, gap (S.L x).u N ≤ 2*κ) :
    Geometry c (P.atQ 0).δ B (orient S N) := by
  have b (i x y) (e : (orient S N).Hit i x y) : slope (orient S N) x y ≤ 4*κ := by
    change ‖((S.L y).face N).u-((S.L x).face N).u‖ ≤ _
    have w := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L x).face N).u
    rw [norm_sub_rev N,face_gap _ n,face_gap _ n] at w
    linarith only [w,near i e.mem x e.left,near i e.mem y e.right]
  refine ⟨⟨a,fun i x y e => (mul_le_mul_of_nonneg_left (b i x y e)
    (mul_pos (by norm_num) p.room.pb).le).trans u,fun i x y e =>
    (mul_le_mul_of_nonneg_left (b i x y e) (by norm_num)).trans v⟩,?_⟩
  intro i x y e
  rw [orient_Q,orient_Q]
  exact (mul_le_mul_of_nonneg_right t (S.positive_d i e.mem).le).trans
    (h ⟨e.mem,e.left,e.right,e.ne⟩)

theorem caps {j₀ : ℕ} (p : Parameters P c B A K R) (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (t : 5*c ≤ τ)
    (k : 0 < κ) (u : 20*B*(4*κ) ≤ c) (v : 402*(4*κ) ≤ (P.atQ 0).δ*(c/2)) :
    Guard.Bound (χ:=χ) (Cap τ κ) (Agreement.Bound j₀) := by
  have narrow : Guard.Bound (χ:=χ) (fun S => ChordsAt τ S ∧ (∀ i ∈ S.M, 201*S.d i < S.r i) ∧
      ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, gap (S.L x).u (S.L y).u ≤ κ) (Agreement.Bound j₀) := by
    have oriented : Guard.Bound (χ:=χ) (fun S => ∃ N, Geometry c (P.atQ 0).δ B (orient S N)) (Agreement.Bound j₀) := by
      obtain ⟨f,s,h⟩ := p.count_at V pv pz
      exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
    obtain ⟨m,r,close⟩ := mesh R3 1 k
    refine oriented.partition m ?_
    rintro S ⟨z,a,b⟩
    obtain ⟨x,q⟩ := S.choose_role 0
    let f := fun i => r (S.L (x i)).u
    refine ⟨Fin m,f,(card_le_univ _).trans (by simp),?_⟩
    intro i _
    have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    refine ⟨_,face p t u v (fun _ _ _ e => z ⟨sub e.mem,e.left,e.right,e.ne⟩)
      (fun _ h => a _ (sub h)) (S.L (x i)).unit ?_⟩
    intro j h y l
    have d := close _ _ (S.L (x j)).unit.le (S.L (x i)).unit.le (mem_fiber.mp h).2
    rw [← dist_eq_norm] at d
    exact (gap_triangle (S.L y).u (S.L (x j)).u _).trans (by
      linarith only [d,b j (sub h) y l _ (q j (sub h)).1])
  refine (Guard.Bound.from_feasible (Guard.wide_count_cost V P pv pz 201)).split narrow ?_
  rintro S ⟨h,b⟩
  let f := fun i => decide (S.r i ≤ 201*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp m).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  exact .inr ⟨fun _ _ _ e => h ⟨sub e.mem,e.left,e.right,e.ne⟩,
    fun _ m => lt_of_not_ge (fun e => z ((eq _ m).symm.trans (decide_eq_true e))),
    fun _ m => b _ (sub m)⟩

end
end Voronoi.Chords
