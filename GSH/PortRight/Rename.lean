module

public import GSH.PortRight.Moving
public import GSH.Mixed.Geom.PersistentView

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
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

variable {P Q : GSH.Recall.Line}

theorem echo (ex : P.Exposed Q r) (endAt : P.site r)
    (h : name.applies P m i j l) (lower : i≤r) (upper : j≤r) :
    name.applies Q m i j l := by
  refine ⟨h.1,?_,(ex.cap upper).mp h.2.2⟩
  have v := h.2.1
  unfold VName.goal at v ⊢
  split at v
  · exact ⟨Nat.lt_of_le_of_lt upper ex.other,(ex.same _ lower).symm.trans v.2.1,
      (ex.orbit_hit upper).mp v.2.2⟩
  exact ⟨(ex.same _ lower).symm.trans v.1,(ex.names endAt upper).mp v.2⟩

theorem changed (past : SamePast (u₀++t) (u₀++t') q)
    (after : headAt u₀+k≤q) (late : headAt u₀<q) :
    Tape.prospect s k t'=Tape.prospect s k t ∧
      ∀ r' : Incidence.Program A M V D b Aux g.d,
        SamePast (r'++t) (r'++t') (headAt r'+(q-headAt u₀)) := by
  obtain ⟨v,h,u,x,y,a,b,c⟩ := GSH.Joining.shared_tail past late
  obtain rfl := List.append_cancel_left h
  rw [a,b]
  have lim : k≤(letters u).length := by omega
  refine ⟨?_,fun r' =>
    ⟨r'++u,x,y,(List.append_assoc ..).symm,(List.append_assoc ..).symm,?_⟩⟩
  · rw [Tape.prospect,Tape.prospect,delay_limit _ _ lim,delay_limit _ _ lim]
  rw [letters_append,List.length_append]
  exact Nat.add_le_add_left c _


end PortRight
end
end GSH.Mixed.Cold

