import Voronoi.Exponent.ArcClose

/-!
# One side of a separated graph near a short arc

The weak wins of each label at the samples suffice to select the
regimes. After this selection only the strict wins on one common
slice are required.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {s : Scale E} {f g h : Frame E} {O U W X Q R : E}
variable {v b c K δ σ ξ η ε r u d : ℝ} {a : ℕ → ℝ} {n i : ℕ} {I : Set ℝ}

/-- The data at the base of one role. -/
structure Reference (s : Scale E) (g f : Frame E) (O : E) (A : α → Site E)
    (Q : E) (K r ξ ε d : ℝ) : Prop where
  direction : ∃ u b, Transverse f g.T u b ∧ 1 ≤ K*u
  orient : 0 ≤ inner ℝ f.e g.e
  angle : 6*ε ≤ |inner ℝ g.N f.N|
  bound : ∀ i, ‖s.v (A i)‖ ≤ K
  gradients : ∀ i, ‖s.Q (A i) O-Q‖ + K^2*r ≤ d
  aligned : ∀ i, Aligned f.N (s.A (A i) O) K ξ
  skew : ∀ i j, i ≠ j → (A i).foot (s.physical O) ≠ (A j).foot (s.physical O)

structure RoleWins (s : Scale E) (O U W : E) (A : α → Site E)
    (n : ℕ) (σ : ℝ) (a : ℕ → ℝ) : Prop where
  start : ∀ i, ∃ Y : E, ‖Y-O‖ ≤ σ ∧ ∀ j, s.f (A j) Y ≤ s.f (A i) Y
  later : ∀ m ∈ Finset.range n, ∀ i,
    ∃ Y : E, Arc O U W Y (a m) σ ∧ ∀ j, s.f (A j) Y ≤ s.f (A i) Y

def Ready (s : Scale E) (f g : Frame E) (O : E) (A : α → Site E)
    (K η ε : ℝ) (I : Set ℝ) (i j : α) : Prop :=
  i ≠ j → Estimate s f O g.T (A i) (A j) K η ε 1 I

theorem Reference.test (ref : Reference s g f O A Q K r ξ ε d)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • g.T) (size : ‖W‖ ≤ K)
    (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (wins : RoleWins s O U W A n σ a) (i j : α) :
    ∀ x ∈ Finset.range n, ∀ y ∈ Finset.range n,
      ¬ Ready s f g O A K η ε (span a v x) i j →
      ¬ Ready s f g O A K η ε (span a v y) i j → x = y := by
  intro x hx y hy nx ny
  by_contra diff
  have ne : i ≠ j := fun eq => nx (fun ne => (ne eq).elim)
  obtain ⟨u,b,dir,margin⟩ := ref.direction
  obtain ⟨Y,dist,wi⟩ := wins.start i
  obtain ⟨Z,dist',wj⟩ := wins.start j
  have inside : Inner s O f.N (A i) (A j) K ξ σ :=
    ⟨ref.bound _,ref.bound _,ref.aligned _,ref.aligned _,ref.skew _ _ ne,
      ⟨Y-O,dist,by simpa using wi j⟩,⟨Z-O,dist',by simpa using wj i⟩⟩
  have win (k : ℕ) (hk : k ∈ Finset.range n) (i j : α) :
      ∃ t ∈ span a v k, ∃ X, Tube f.N g.T K ξ X ∧ s.f (A j) (O+t • X) ≤ s.f (A i) (O+t • X) := by
    obtain ⟨P,arc,prefer⟩ := wins.later _ hk i
    have e := list.along lo line size hk arc
    have p := (list.center lo hi k).1
    let V := (a k*v)⁻¹ • (P-O-(a k*v) • g.T)
    have small : ‖V‖ ≤ ξ := by
      unfold V
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
      exact (mul_le_mul_of_nonneg_left e (inv_pos.mpr p).le).trans
        ((show (a k*v)⁻¹*(δ*(a k*v)) = δ by rw [mul_comm δ,inv_mul_cancel_left₀ p.ne']).trans_le target)
    have eq : O+(a k*v) • (g.T+V) = P := by
      unfold V
      rw [smul_add,smul_smul,mul_inv_cancel₀ p.ne',one_smul]
      abel
    refine ⟨a k*v,⟨by linarith only [p],by linarith only [p]⟩,g.T+V,
      ⟨0,V,by simpa using (zero_le_one.trans acc.big),small,by simp⟩,?_⟩
    rw [eq]
    exact prefer j
  have outside (k : ℕ) (hk : k ∈ Finset.range n) :
      Outer s O f.N g.T (A i) (A j) K ξ σ (span a v k) := by
    refine ⟨?_,win k hk i j,win k hk j i⟩
    intro t ht
    obtain ⟨p,small,close⟩ := list.bounds lo hi hk ht
    exact ⟨p,small.trans limit,close⟩
  obtain ⟨G,proof⟩ := inside.prepare acc dir g.normT margin
  have useful (k : ℕ) (hk : k ∈ Finset.range n) (good : Stable G ξ (span a v k)) :
      Ready s f g O A K η ε (span a v k) i j :=
    fun _ => proof _ good (outside _ hk)
  have cut := list.candidates (list.pc.trans_le lo)
  rcases cut.gap _ hx _ hy diff with p|p
  · rcases p.stable list.px G with a|b
    · exact nx (useful _ hx a)
    · exact ny (useful _ hy b)
  · rcases p.stable list.px G with b|a
    · exact ny (useful _ hy b)
    · exact nx (useful _ hx a)

theorem Reference.side (ref : Reference s g f O A Q K r ξ ε d)
    {V : Finset ι} {P : ι → E} {labels : ι → α} {t : ℝ}
    (big : 1 ≤ K) (small : 2*t ≤ r) (ready : ∀ i j, Ready s f g O A K η ε I i j)
    (wins : Comparisons.UniqueWins V labels (fun i z => s.f (A i) (P z))) :
    SeparatedSide s g f O V P A labels Q t K d η ε 1 I := by
  obtain ⟨u,b,dir,_⟩ := ref.direction
  refine ⟨zero_le_one.trans big,?_,ref.orient,ref.angle,ref.bound,?_,ready,wins⟩
  · rw [dir.eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,f.eT,f.eN]
    ring
  · intro i
    linarith only [ref.gradients i,mul_le_mul_of_nonneg_left small (sq_nonneg K)]

end Voronoi.Exponent.Local
