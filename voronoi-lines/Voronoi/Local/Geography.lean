import Voronoi.Local.Grid

/-!
# The hypothesis only involves the two actual contact sets
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

def LocalOrder {ι : Type} (K : ℝ) (Q : Finset ι → ι → R3) (d t : Finset ι → ℝ)
    (M : Finset (Finset ι)) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, K*d i ≤ d j →
    Metric.diam ((Q i '' (i : Set ι)) ∪ (Q j '' (j : Set ι))) ≤ 1024*d j → t i ≤ K*t j

/-- Nearness is measured on the scale of the second mark. -/
def Close {ι : Type} (Q : Finset ι → ι → R3) (d : Finset ι → ℝ)
    (i j : Finset ι) : Prop :=
  Metric.diam ((Q i '' (i : Set ι)) ∪ (Q j '' (j : Set ι))) ≤ 1024*d j

/-- Two disjoint subintervals inside the interval of i, with three spatial comparisons. -/
structure Fork {ι : Type} (K : ℝ) (Q : Finset ι → ι → R3) (d t : Finset ι → ℝ)
    (i j k : Finset ι) : Prop where
  left : K*d i < d j
  later : d j < d k
  middle : K*t j < d k
  right : K*t k < t i
  ij : Close Q d i j
  jk : Close Q d j k
  ik : Close Q d i k

def Free {ι : Type} (K : ℝ) (Q : Finset ι → ι → R3) (d t : Finset ι → ℝ)
    (M : Finset (Finset ι)) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M, ¬ Fork K Q d t i j k

theorem LocalOrder.free {ι : Type} {q : Finset ι → ι → R3} {d t : Finset ι → ℝ}
    {M : Finset (Finset ι)} (p : LocalOrder K q d t M) : Free K q d t M :=
  fun i mi _ _ k mk f => f.right.not_ge (p i mi k mk (f.left.trans f.later).le f.ik)

abbrev Law (K : ℝ) (S : Sample R3) (t : Finset S.label → ℝ) :=
  Free K S.Q S.d t S.M

theorem Law.sub (v : Law K S t) (b : I ⊆ S.M) : Law K (S.within I b) t :=
  fun i mi j mj k mk => v i (b mi) j (b mj) k (b mk)

theorem Law.face (v : Law K S t) (N : R3) : Law K (Bundle.orient S N) t := by
  have eq : (Bundle.orient S N).Q = S.Q := funext fun _ => funext fun _ => Bundle.orient_Q _
  unfold Law
  rw [eq]
  exact v

theorem Cells.close (h : Cells S C₀) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (sub : C₀ i ⊆ C₀ j) : Close S.Q S.d i j := by
  let U := (S.Q i '' (i : Set S.label)) ∪ (S.Q j '' (j : Set S.label))
  have mem (X) (e : X ∈ U) : X ∈ C₀ j := by
    rcases e with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact sub (h.mem _ mi _ hx)
    exact h.mem _ mj _ hx
  exact Metric.diam_le_of_forall_dist_le
    (mul_nonneg (by norm_num) (S.positive_d _ mj).le) fun x hx y hy =>
      h.near _ mj _ (mem _ hx) _ (mem _ hy)

theorem Cells.pressure (h : Cells S C₀) (v : Law K S t) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (mk : k ∈ S.M) (s : C₀ i ⊆ C₀ j) (u : C₀ j ⊆ C₀ k)
    (gap : K*S.d i < S.d j) (later : S.d j < S.d k) (mid : K*t j < S.d k) : t i ≤ K*t k := by
  by_contra! deny
  exact v _ mi _ mj _ mk ⟨gap,later,mid,deny,h.close mi mj s,h.close mj mk u,h.close mi mk (s.trans u)⟩

theorem Cells.tree (h : Cells S C₀) (p : ∀ i ∈ S.M, Falling.left P S i < t i) :
    Tree S.M (Falling.left P S) t C₀ := by
  refine ⟨p,?_,fun _ mi _ mj _ x y e => h.nested _ mi _ mj x y ((left_le P).mp e)⟩
  intro i mi
  obtain ⟨x,hx,_⟩ := (S.s.mark _ mi).attained
  exact ⟨_,h.mem _ mi _ hx⟩

theorem grids (pack : Spatial.Packing R3 8 m) (S : Sample R3) :
    ∃ c : Finset S.label → ℕ, (S.M.image c).card ≤ m*2+1 ∧
      ∀ i ∈ S.M, ∃ C₀, Cells (S.piece c i) C₀ := by
  let A := S.M.biUnion (Anchors.feet S)
  have inside (i) (hi : i ∈ S.M) : Anchors.feet S i ⊆ A :=
    fun _ e => mem_biUnion.mpr ⟨i,hi,e⟩
  obtain ⟨F,u⟩ := Anchors.grids pack A
  choose! c low pad using fun i (h : i ∈ S.M) =>
    u _ (inside _ h) _ (S.positive_d i h) (Anchors.exact_width h)
  refine ⟨c,?_,?_⟩
  · have sub : S.M.image c ⊆ range (m*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (low i hi)
    exact (card_le_card sub).trans_eq (card_range _)
  intro i _
  refine choose_cells (F (c i)) (fun _ h => inside _ (mem_fiber.mp h).1) ?_
  intro j hj
  obtain ⟨h,e⟩ := mem_fiber.mp hj
  rw [← e]
  exact pad j h

end
end Voronoi.Local
