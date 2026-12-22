import Voronoi.Plateaus.Mix

/-!
# A single pair budget for all width ranges
-/

namespace Voronoi.Plateaus

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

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

variable {g : ℕ → ℕ} {n' m' : ℕ}

def Mixed (S : Sample R3 χ) (c ε η J : ℝ) (n n' : ℕ) (w : Finset S.label → ℝ) :=
  ∃ a t h, ∃ tag : Keys S n, ∃ axis, Cross S c ε η J a t h w tag axis ∧
    (∀ i ∈ S.M, 0 < h i) ∧ Flats S c ε η J h w n'

def Initial (c ε η J : ℝ) (n n' : ℕ) (S : Sample R3 χ) :=
  ∃ w, Mixed S c ε η J n n' w ∧ ∀ i ∈ S.M, S.d i = w i

def Borrowing (c ε η J : ℝ) (n n' : ℕ) (S : Sample R3 χ) :=
  ∃ w, Mixed S c ε η J n n' w ∧ ∀ i ∈ S.M, S.d i ≤ (η/100000)*w i

theorem initial (V : Motion χ) (P : Angles χ) (s : Slow f) (s' : Slow g)
    (d : Scales.Run (χ:=χ) c ε η J n m f) (d' : Scales.Run (χ:=χ) c ε η J n' m' g)
    (u : Spacing 2 ε M) : Guard.Bound (χ:=χ) (Initial c ε η J n n') := by
  refine Guard.Bound.of_feasible
    (by_width R3 V (n:=count V m m') (R:=M) (Width.band_count V P) (fee_slow V s s') ?_)
  rintro q S ⟨w,⟨a,t,h,tag,axis,p,ph,flat⟩,b⟩
  refine ⟨id,w,p.tasks V q d d' u ph flat ?_⟩
  rintro F l ⟨D,v,e⟩
  exact ⟨D,v,fun i r => (b _ (l r)).symm ▸ e _ r⟩

theorem Cross.constant (p : Cross S c ε η J a t h w tag axis)
    (ph : ∀ i ∈ S.M, 0 < h i) (sub : I ⊆ S.M) (band : OneBand I w) :
    ∃ H, 0 < H ∧ ∀ i ∈ I, h i = H := by
  rcases I.eq_empty_or_nonempty with rfl|⟨i,mi⟩
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨D,l,b⟩ := band
  have cmp (i) (mi : i ∈ I) (j) (mj : j ∈ I) : h i ≤ h j := by
    by_contra! deny
    linarith only [p.big _ (sub mj) _ (sub mi) deny,p.below _ (sub mi),
      (b _ mi).2,(b _ mj).1,l]
  exact ⟨h i,ph _ (sub mi),fun _ mj => le_antisymm (cmp _ mj _ mi) (cmp _ mi _ mj)⟩

theorem borrowing (V : Motion χ) (p : Setup c ε η J) (s : Slow f) (s' : Slow g)
    (d : Scales.Run (χ:=χ) c ε η J n m f) (d' : Scales.Run (χ:=χ) c ε η J n' m' g)
    (u : Spacing 2 ε M) : Guard.Bound (χ:=χ) (Borrowing c ε η J n n') := by
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine p)
  refine Ribbon.spatial_radius R3 V (a:=count V m m') (b:=m'+1) (m:=l) (R:=M)
    (fee_slow V s s') s'.density ?_
  rintro S ⟨w,⟨a,t,h,tag,axis,z,ph,flat⟩,short⟩
  refine ⟨id,w,z.tasks V _ d d' u ph flat (fun _ _ _ => trivial),?_⟩
  intro F sub Z band fit
  obtain ⟨H,pos,eq⟩ := z.constant ph sub band
  obtain ⟨_,_,_,_,v⟩ := flat H pos F sub eq
  refine cut (S.within F sub) w id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I b O B _ l near
  exact (v.sub b).translated (O:=O) d' (fun _ m => short _ (sub (b m))) l near

def Either (c ε η J : ℝ) (n n' : ℕ) (S : Sample R3 χ) :=
  ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Initial c ε η J n n' (S.piece z i) ∨ Borrowing c ε η J n n' (S.piece z i)

theorem either (V : Motion χ) (P : Angles χ) (h : Setup c ε η J)
    (e : 100*c ≤ (P.atQ 0).δ) (n n' : ℕ) : Guard.Bound (χ:=χ) (Either c ε η J n n') := by
  obtain ⟨m,f,s,d⟩ := Scales.run P h.pos e ε η J n
  obtain ⟨m',g,s',d'⟩ := Scales.run P h.pos e ε η J n'
  obtain ⟨M,u⟩ := spacing 2 h.pe
  exact (initial V P s s' d d' u).split (borrowing V h s s' d d' u) (fun _ v => v)

end
end Voronoi.Plateaus
