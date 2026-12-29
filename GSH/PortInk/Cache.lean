module

public import GSH.PortQueue.Read
public import GSH.PortLook.Sweep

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

open GSH.Beacon
open Mix.Residues
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}

namespace Ink
open Bulletin

theorem sameTape (a : Int) (o : Pay.Tape (Content p M V)) :
    Transport.tape (-(a%U.total)) o=Transport.tape (-a) o := by
  have item : Transport.item (p:=p) (M:=M) (V:=V) (-(a%U.total))=Transport.item (-a) := by
    funext t
    obtain ⟨v,z⟩ := t
    cases z with
    | inr => rfl
    | inl post =>
      simp only [Transport.item,Transport.entry,Transport.post,Int.neg_neg,
        Archive.shift_eq (U:=U) _ (Int.emod_emod a U.total)]
  unfold Transport.tape
  rw [item]

def currentCache (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (r q : Nat) (c : Stored p M V) :=
  Register.capture p.L (Transport.tape (-(q:Int))
    (Pay.Tape.advance (capElapsed (Almanac.permitted L) F.changed p.L.d w r q)
      (F.newer w q) (Register.reveal Content.target c)))

theorem remember (F : Almanac T R s C L (Record D M V b Aux)) :
    Arc (currentCache F) := by
  have view := (F.recorded.elapsed_arc p.L.d).two F.newer_marked.right Prod.mk
  apply (view.two (Marked.position U.pos).right
    (fun h q c => Register.capture p.L (Transport.tape (-q)
      (Pay.Tape.advance h.1 h.2 (Register.reveal Content.target c))))).congr
  intro w r q _ _
  funext c
  dsimp only [currentCache]
  rw [sameTape]

theorem cache_eq (F : Almanac T R s C L (Record D M V b Aux))
    (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d) (j : Nat) :
    currentCache F (S.script t) S.first (S.position t j) S.cache=
      Register.capture p.L (Transport.tape (-(S.position t j:Int)) (S.uncut F t j)) := rfl


end Ink

end
end GSH.Mixed.Cold

