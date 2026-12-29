module

public import GSH.PortDraw.Budget

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

open GSH.Settling
variable {ahead : Dispatch.Out p M V}
    {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

open GSH.Joining
variable {Y Fields : Type} {Q : Inquiry (Symbol A M (Record D M V b Aux) g.d) Fields V}
    {rho : Q.Reader} {door : Interface rho Y}
    {v₃ v₄ : rho.Display}
    {w₁ w₂ : Wire A M (Record D M V b Aux) Y g.d}

variable {wd wa wc : Wire A M (Record D M V b Aux) Y g.d}
    {ls ts : Incidence.Program A M V D b Aux g.d}
    {n₀ slack h₀ offset : Nat} {code : Option Nat}

theorem shift_window (ready : F.uReady J.S t i)
    (long : wireLead p≤5*((p.L.H+1)/2))
    (small : cut≤h₀+3*g.d)
    (window : WindowOffer F t (F.uFirst J.S t i) q ahead post) :
    (F.line t).clock s.δ (i+(cut-h₀))+449*s.δ≤(F.line t).clock s.δ q := by
  have lo := Nat.le_of_lt (F.u_strict J.S ready)
  have l := (F.line t).ordered s.δ lo
  have charge := (window.charge ready.1).2
  have short : cut-h₀≤s.δ := by
    have:=F.space.facts
    have:=F.space.large
    omega
  have := (F.line t).at_most s.δ (Nat.le_add_right i (cut-h₀))
  have := Nat.mul_le_mul_right s.δ long
  rw [wireLead_eq,Nat.mul_assoc 5] at this
  unfold Dossier.lead at this
  omega

theorem recode (window : WindowOffer F t i q ahead post) (eq : post=none ↔ code=none) :
    WindowOffer F t i q ahead code := by
  refine ⟨window.ranks,window.first,?_⟩
  intro z hz
  exact ⟨(window.every z hz).1,by
    have : ∀ v, OnTarget post v → OnTarget code v := by
      intro v a
      cases code <;> cases post <;> cases v <;> simp_all only [OnTarget,
        reduceCtorEq,iff_false,iff_true,not_true_eq_false]
    exact this _ (window.every z hz).2⟩


end PortFront
end
end GSH.Mixed.Cold

