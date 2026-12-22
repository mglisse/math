import Voronoi.Scales.Inner

/-!
# Combining the two orders for variable transverse units
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

def Enlarged (K c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t w, ∃ tag : Keys S n, ∃ axis, Plan S K c ε η J a t w tag axis ∧
    ∀ i ∈ S.M, S.d i ≤ (η/100000)*w i

theorem enlarged (V : Motion χ) (p : Setup c ε η J) (s : Slow f) (d : Trial (χ:=χ) K c ε η J n m f)
    (g : Spacing K ε η M) : Guard.Bound (χ:=χ) (Enlarged K c ε η J n) := by
  obtain ⟨l,cut⟩ := smaller_balls R3 (fine p)
  refine Ribbon.spatial_radius R3 V (a:=steps V m) (b:=m+1) (m:=l) (R:=M)
    (price_slow V s) s.density ?_
  rintro S ⟨a,t,w,tag,axis,h,short⟩
  refine ⟨id,w,h.tasks V d g _ (fun _ _ _ => trivial),?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) w id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I b O B pb u near
  exact ((h.sub sub).sub b).translated (O:=O) d (fun _ m => short _ (sub (b m))) pb u near

theorem planned (V : Motion χ) (P : Angles χ) (h : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    (K : ℝ) (n : ℕ) : Guard.Bound (χ:=χ) (Planned K c ε η J n) := by
  obtain ⟨m,f,s,d⟩ := trial P h.pos g K ε η J n
  obtain ⟨M,u⟩ := spacing K h.pe h.ph
  refine (kept V P s d u).split (enlarged V h s d u) ?_
  rintro S ⟨a,t,w,tag,axis,v⟩
  let r := fun i => decide (S.d i = w i)
  refine ⟨r,?_⟩
  intro i _
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece r i).M) : r j = r i := (mem_fiber.mp m).2
  by_cases e : r i = true
  · exact .inl ⟨a,t,w,tag,axis,v.sub sub,fun _ l => of_decide_eq_true ((eq _ l).trans e)⟩
  exact .inr ⟨a,t,w,tag,axis,v.sub sub,fun j l => (v.kind _ (sub l)).resolve_left
    (fun z => e ((eq j l).symm.trans (decide_eq_true z)))⟩

end
end Voronoi.Scales
