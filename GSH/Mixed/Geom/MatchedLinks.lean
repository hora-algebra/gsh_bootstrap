module

public import GSH.Mixed.Geom.NextLinks

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture


variable {t₄ u₄ : Program A M V D b Aux g.d}
    {G : Board K H (Record D M V b Aux) g.d}

/-- Geometric content of the agreement alternative at two matching
physical cuts in the restarted scripts. -/
structure MatchedLinks (F : Almanac T R s C L (Record D M V b Aux))
    (S : Station K P) (G : Board K H (Record D M V b Aux) g.d)
    (t u : Program A M V D b Aux g.d) (q q' j j' k : Nat) : Prop where
  close : Boundary.Close F t u j j'
  old : Alive (F.line t) q
  new : Alive (F.line u) q'
  seals : RoleSeam L t u j j' q q'
  split : NoSplit L t q ↔ NoSplit L u q'
  phase : EqAt a₀ ((j':Int)-j) q q'
  main : Retains F S G t u q q' j j'
  distant : j+s.δ+200*s.R≤(F.line t).next q
  anchor : F.okHigh S G t q → j+s.δ+200*s.R≤F.firstAt S G t q
  joint : Late F t u (j+k) (j'+k)
  charge : (F.line t).clock s.δ (j+k) ≤ (F.line t).clock s.δ q+547*s.δ
  charge' : (F.line u).clock s.δ (j'+k) ≤ (F.line u).clock s.δ q'+547*s.δ
  later : ∀ x y, (F.line t).next q≤x → (F.line u).next q'≤y → x+j'=y+j →
    (F.line t).site x → (F.line u).site y →
    (F.line t).clock s.δ x≤(F.line t).clock s.δ q+1000000*s.δ →
    (F.line u).clock s.δ y≤(F.line u).clock s.δ q'+1000000*s.δ →
    Retains F S G t u x y j j'

theorem NextLink.nosplit (l : NextLink F₀ t₀ u₀ n m i q j j' k) :
    NoSplit L t₀ i ↔ NoSplit L u₀ q := by
  obtain ⟨_,_,_,d,lo,hi⟩ := l.connects
  exact d.nosplit (by omega) (by omega)

theorem Paired.boundary (h : Paired L t₀ t₁ i i' j j')
    (d : NextLink F₀ t₀ u₀ n m i q j j₁ k) (d' : NextLink F₀ t₁ u₁ n' m' i' q' j' j₂ k)
    (a : Chapter L t₀ u₀ n m i) (b : Chapter L t₁ u₁ n' m' i')
    (last : Boundary.AtLast F₀) (x : i≤j) (y : i'≤j')
    (u : j₁≤(F₀.line u₀).next q) (v : j₂≤(F₀.line u₁).next q')
    (joint : Late F₀ u₀ u₁ (j₁+k) (j₂+k)) (before : Boundary.Suffix F₀ t₀ t₁ j j') :
    Boundary.Close F₀ u₀ u₁ j₁ j₂ ∧ RoleSeam L u₀ u₁ j₁ j₂ q q' := by
  have pair := h.chapters a b d.early d'.early d.eq d'.eq d.adjust d'.adjust d.new d'.new
  have old : q≤j₁ := by have := d.eq;have := d.adjust;omega
  have new : q'≤j₂ := by have := d'.eq;have := d'.adjust;omega
  refine ⟨pair.close last old new joint ?_,pair.roles⟩
  intro z pos le
  rw [←d.read x u le,←d'.read y v le]
  exact before.seen z pos

end
end GSH.Relocation


